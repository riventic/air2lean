import Proofs.Shared.Counted.Loop
import Proofs.Sync.RwRead.Start
import Proofs.Sync.RwRead.Stop

/-!
# `rwLockRead` and `rwLockSnapshotPair`, once for every translation and every implementation

The two reader/writer lock clients of `examples/sync` as a code structure (`RwReadCode`): the
programs' generated functions with their unfolding equations over a normal form (`writer`: the
counted loop of `Proofs/Shared/Counted/Loop.lean`, under the write lock; `readShared`: `readOf`; the two
`main`s: its `mainOf` with the tails `readTailOf` and `pairTailOf`), and the lock the code calls
as its contract (`RwLockImpl`). The walks (`writer_wp`: two increments of `n`, each under the
write lock; `readShared_wp`: a read of `n` under the read lock; `read_wp` and `pair_wp`: the
`main`s) and the results (`read_spec`, `read_safe`, `pair_spec`, `pair_safe`) are stated once,
for every instance: they use only the contract's rules (through the protocol's operations,
`Proofs/Sync/RwRead/Ops.lean`) and never unfold an implementation. An instance supplies a
translation's names (its spawn target, locals, exits, the value its `main`s store into the lock
with its bytes) and the code equations; it proves nothing about the protocol.

The `Shared`'s layout (`Counted.Site`): the lock at `so`, after the `io` of the `std.Io` clients
(`so = 16`, the default) or at 0 (`std.Thread`'s, which have none), then `n` at `so + 40`.
-/

namespace Zig
namespace RwRead

open Conc Conc.Proto Zig Zig.FAssn Counted

namespace RwReadCode

variable {Tgt σ E : Type}

/-- `readShared` in normal form: the shared lock (at `p + so`), the load of `n` (at `p + so + 40`),
the shared unlock; `fin` is the generated match on the function's exit. -/
def readOf [Inhabited σ] (so : Nat) (lockShared unlockShared : Ptr → Io → ConcM Tgt Unit)
    (ret : BitVec 32 → E) (fin : E → ConcM Tgt (BitVec 32)) (p : Ptr) :
    ConcM Tgt (BitVec 32) := do
  let e ← StateT.run' ((do
      let pl ← callMC (objPtr so p)
      let io ← callMC (ioOf so p)
      let _ ← callC (lockShared pl io)
      let pn ← callMC (ptrProject p (·.add ((so + 40 : Nat) : Int)))
      let v ← Zig.load (BitVec 32) 4 pn
      let pl ← callMC (objPtr so p)
      let io ← callMC (ioOf so p)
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
def pairTailOf (so : Nat) (lockShared unlockShared : Ptr → Io → ConcM Tgt Unit)
    (ret : Except ErrName (BitVec 32) → E) (io : Io) (p : Ptr) (tid : ThreadId) :
    CM Tgt σ E := do
  let pl ← callMC (objPtr so p)
  let _ ← callC (lockShared pl io)
  let pn ← callMC (ptrProject p (·.add ((so + 40 : Nat) : Int)))
  let a ← Zig.load (BitVec 32) 4 pn
  let pn ← callMC (ptrProject p (·.add ((so + 40 : Nat) : Int)))
  let b ← Zig.load (BitVec 32) 4 pn
  let pl ← callMC (objPtr so p)
  let _ ← callC (unlockShared pl io)
  let _ ← joinC tid
  let x ← Zig.mul false (10 : BitVec 32) a
  let y ← Zig.add false x b
  pure (ret (.ok y))

/-- The lock's start value, in bytes. -/
def lockBytes : Array Byte := Enc.fields 40 [(0, Enc.encode (0 : BitVec 64)),
  (32, Enc.encode (0 : BitVec 32)), (8, Enc.fields 24 [(0, Enc.encode (0 : BitVec 64)),
    (8, Enc.encode (0 : BitVec 32)), (12, Enc.encode (0 : BitVec 64))])]

end RwReadCode

/-- The code of `rwLockRead` and `rwLockSnapshotPair` in a program's generated code (module
doc). -/
structure RwReadCode (Tgt : Type) where
  /-- The lock's offset in the `Shared` (`Counted.Site`). -/
  so : Nat := 16
  so_ok : so = 0 ∨ so = 16 := by decide
  /-- The reader/writer lock the code calls, and its mutexes' contended value. -/
  Lk : RwLockImpl Tgt
  c : Nat := 2
  c_ok : c = 1 ∨ c = 2 ∨ c = 3 := by decide
  hLk : Lk.c = c
  /-- What each `main` stores: the lock's start value (no reader and no writer, a semaphore with no
  permit, free mutexes), or with no `io` the whole `Shared`, that value and `n = 0`. -/
  μ : Type
  [enc : Enc μ]
  zL : μ
  zL_bytes : Enc.encode zL =
    if so = 0 then Enc.fields 48 [(0, RwReadCode.lockBytes), (40, Enc.encode (0 : BitVec 32))]
    else RwReadCode.lockBytes
  /-- `writer`: the counted loop under the write lock. -/
  W : Counted.Code Tgt Lk.lock Lk.unlock so ((so + 40 : Nat) : Int)
  /-- `readShared`: its locals and exit, the generated match on its exit. -/
  σs : Type
  [inhs : Inhabited σs]
  Es : Type
  sret : BitVec 32 → Es
  sfin : Es → ConcM Tgt (BitVec 32)
  sfin_ret : ∀ v, sfin (sret v) = pure v := by intros; rfl
  readShared : Ptr → ConcM Tgt (BitVec 32)
  readShared_eq : ∀ p, readShared p =
    RwReadCode.readOf (σ := σs) so Lk.lockShared Lk.unlockShared sret sfin p
  /-- The writer's spawn target and its inverse (`wOf`: a target's `Shared`); the writer's
  target runs `writer`. -/
  sw : Ptr → Tgt
  wOf : Tgt → Option Ptr
  hsw : ∀ p, wOf (sw p) = some p := by intros; rfl
  dispatch : Tgt → ConcM Tgt Unit
  dispatch_eq : ∀ tgt p, wOf tgt = some p → dispatch tgt = (fun _ => ()) <$> W.work p := by
    intro tgt p h; cases tgt <;> cases h; rfl
  /-- The two `main`s: the `Shared` with its start value, then the program's tail (`rwLockRead`:
  `readTailOf`; `rwLockSnapshotPair`: `pairTailOf`). -/
  R : Counted.Main Tgt (so + 48) so ((so + 40 : Nat) : Int) 8 sw zL (RwReadCode.readTailOf readShared)
  P : Counted.Main Tgt (so + 48) so ((so + 40 : Nat) : Int) 8 sw zL
    (RwReadCode.pairTailOf so Lk.lockShared Lk.unlockShared)

namespace RwReadCode

attribute [instance] RwReadCode.enc RwReadCode.inhs

variable {Tgt : Type} (K : RwReadCode Tgt)

/-- The `Shared`'s site after `n` globals, with the environment of the instance's lock. -/
abbrev site (n : Nat) : Site where
  b := n
  env := K.Lk.env ⟨⟩
  so := K.so
  so_ok := K.so_ok
  c := K.c
  c_ok := K.c_ok

variable [Site]

/-- The site of the walks: any one with the instance's layout whose protocol gives the lock's
environment. -/
structure At : Prop where
  so_eq : Site.so = K.so
  c_eq : K.Lk.c = Site.c
  gives : (proto K.wOf).Gives (K.Lk.env ⟨⟩)

variable {K}

/-! ## `writer` -/

/-- `writer`'s fact after `k` runs of its loop: thread `t` did `k` increments and holds no
lock. -/
def writerAt (rp : Res) (t : ThreadId) (k : Nat) (G : ThreadId → Gh) (m : Mem) : Prop :=
  (proto K.wOf).inv (upd G t (gO rp (.wr k))) m

/-- One run of `writer`'s loop: `io`, `lockUncancelable`, the increment of `n`, `io`, `unlock`.
Walked by `fsym` in its `WP` mode, with the protocol's steps and the lock's contract as rules. -/
theorem At.loop_body (hS : K.At) (rp : Res) (hp : rp.Plain)
    (t : ThreadId) (s : K.W.σ) (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (h : K.W.Inv t (writerAt (K := K) rp t) s G m d) :
    (proto K.wOf).WP t ((K.W.body cPtr).run s) (fun r G' m' d' =>
      if K.W.again r.1 then K.W.Inv t (writerAt (K := K) rp t) r.2 G' m' d' ∧
        (d' < d ∨ d' = d ∧ (fun _ => 0) r.2 < (fun (_ : K.W.σ) => 0) s)
      else K.W.Post t (writerAt (K := K) rp t) r G' m' d') G m d := by
  obtain ⟨hc, k, (hi : (proto K.wOf).inv (upd G t (gO rp (.wr k))) m), hk, hle⟩ := h
  rw [K.W.body_eq_at (no' := ((Site.so + 40 : Nat) : Int)) hS.so_eq.symm (by rw [hS.so_eq]),
    Counted.bodyOf]
  fsym [wp_tickO (wOf := K.wOf) hp,
    WP.liftMem_pure (projI (wOf := K.wOf) _ _) rfl,
    WP.liftMem_pure (objI (wOf := K.wOf) _) rfl,
    wp_ioAt (wOf := K.wOf) (gO_live _ _), wp_ioAt (wOf := K.wOf) (gW_live _ _ _),
    wp_lock (wOf := K.wOf) K.Lk hS.c_eq hS.gives rfl _ hp,
    wp_ownN (wOf := K.wOf), wp_own (wOf := K.wOf),
    wp_unlockN (wOf := K.wOf) K.Lk hS.c_eq hS.gives rfl _ _ hp,
    K.W.kB_mid, K.W.kB_stop, Counted.stepOf, K.W.cnt_setCnt, K.W.again_rep, K.W.again_stop,
    Counted.Code.Inv, Counted.Code.Post, writerAt]

/-- **`writer`**: two runs of its loop (`Counted.Code.work_wp`). -/
theorem At.writer_wp (hS : K.At) (rp : Res) (hp : rp.Plain)
    (t : ThreadId) (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (hi : (proto K.wOf).inv (upd G t (gO rp (.wr 0))) m) (hc : m.current = t) :
    (proto K.wOf).WP t (K.W.work cPtr) (fun _ G' m' _ => m'.current = t ∧
      (proto K.wOf).inv (upd G' t (gO rp (.wr 2))) m') G m d :=
  K.W.work_wp (proto K.wOf) t (writerAt (K := K) rp t) cPtr (hS.loop_body rp hp t) G m d hi hc

/-- **The spawn targets**: a target the protocol admits is the writer's on the `Shared`, so
`dispatch` runs `writer`, then its end (`kid_end`). -/
theorem At.dispatch_wp (hS : K.At) (tgt : Tgt) (g : Gh)
    (hg : (proto K.wOf).init tgt g) (u : ThreadId) (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (hu : 0 < u) (hgu : G u = g) (hi : (proto K.wOf).inv G m) :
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
  refine WP.map (WP.mono ?_ (hS.writer_wp rp (Res.plain_of hplain) 1 G _ d
    (by rw [show gO rp (.wr 0) = G 1 from hgu.symm, upd_same]; exact hcur) rfl))
  rintro _ G' m' _ ⟨-, hi'⟩
  exact kid_end (FAssn.Unshared.plain rp hplain) hi'

/-! ## `readShared` -/

/-- **`readShared`** by a thread at the place `y`: `io`, the shared lock, the load of `n` through
the share, `io`, the shared unlock. Its value is the writer's increments at the time of the lock
(`cnt Y`, at client parts `Y` with the threads' fact and the caller at `y`). -/
theorem At.readShared_wp (hS : K.At) (rp : Res) (hp : rp.Plain)
    (t : ThreadId) (y : Ph) (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (hi : (proto K.wOf).inv (upd G t (gO rp y)) m) (hc : m.current = t) :
    (proto K.wOf).WP t (K.readShared cPtr) (fun v G' m' _ => m'.current = t ∧
      (∃ (Y : ThreadId → Ph) (ts : Array ThreadRec), Thr Y ts ∧ Y t = y ∧
        v = BitVec.ofNat 32 (cnt Y)) ∧
      (proto K.wOf).inv (upd G' t (gO rp y)) m') G m d := by
  rw [K.readShared_eq, readOf, ← hS.so_eq]
  fsym [WP.liftMem_pure (projI (wOf := K.wOf) _ _) rfl,
    WP.liftMem_pure (objI (wOf := K.wOf) _) rfl,
    wp_ioAt (wOf := K.wOf) (gO_live _ _), wp_ioAt (wOf := K.wOf) (gR_live _ _ _ _),
    wp_lockShared (wOf := K.wOf) K.Lk hS.c_eq hS.gives rfl _ hp,
    wp_loadShare (wOf := K.wOf),
    wp_unlockShared (wOf := K.wOf) K.Lk hS.c_eq hS.gives rfl _ hp, K.sfin_ret]

/-- `main`'s read of `n` while the writer runs (`readShared_wp` at `run`): 0, 1 or 2. -/
theorem At.readShared_run (hS : K.At) (rp : Res) (hp : rp.Plain)
    (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (hi : (proto K.wOf).inv (upd G 0 (gO rp .run)) m) (hc : m.current = 0) :
    (proto K.wOf).WP 0 (K.readShared cPtr) (fun v G' m' _ => m'.current = 0 ∧ v.toNat ≤ 2 ∧
      (proto K.wOf).inv (upd G' 0 (gO rp .run)) m') G m d := by
  refine WP.mono ?_ (hS.readShared_wp rp hp 0 .run G m d hi hc)
  rintro v G' m' _ ⟨hc', ⟨Y, ts, hT, -, rfl⟩, hi'⟩
  exact ⟨hc', hT.cnt_toNat_le, hi'⟩

/-- `main`'s read of `n` after its join (`readShared_wp` at `done`): 2. -/
theorem At.readShared_done (hS : K.At) (rp : Res) (hp : rp.Plain)
    (G : ThreadId → Gh) (m : Mem) (d : Nat)
    (hi : (proto K.wOf).inv (upd G 0 (gO rp .done)) m) (hc : m.current = 0) :
    (proto K.wOf).WP 0 (K.readShared cPtr) (fun v G' m' _ => m'.current = 0 ∧ v.toNat = 2 ∧
      (proto K.wOf).inv (upd G' 0 (gO rp .done)) m') G m d := by
  refine WP.mono ?_ (hS.readShared_wp rp hp 0 .done G m d hi hc)
  rintro v G' m' _ ⟨hc', ⟨Y, ts, hT, h0, rfl⟩, hi'⟩
  refine ⟨hc', ?_, hi'⟩
  show (BitVec.ofNat 32 (cnt Y)).toNat = 2
  rw [hT.done h0]
  rfl

/-! ## The `main`s -/

omit [Site] in
variable (K) in
/-- The start value has the lock's 40 bytes, or the `Shared`'s 48. -/
theorem zL_size : (Enc.encode K.zL).size = if K.so = 0 then 48 else 40 := by
  rw [K.zL_bytes]; split <;> decide +kernel

/-- **`rwLockRead`'s `main`**, from the start memory `m₀` of globals that fit and give the site's
environment: the `Shared` on its stack (the block after the globals) starts the protocol
(`inv_start`), the spawn, a read while the writer runs, the join, the read after it, the free. -/
theorem At.read_wp (hS : K.At) {σ₀ : Placement}
    {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
    (hgs : gs.length = StructSite.b) (hE : (Mem.ofGlobals σ₀ gs).Knows StructSite.env) {m₀ : Mem}
    (hm₀ : m₀ = Mem.ofGlobals σ₀ gs) (io : Io) (d : Nat) :
    (proto K.wOf).WP 0 (K.R.main io) QRead G0 { m₀ with current := 0 } d := by
  cases io
  obtain ⟨rG, hrG, ho, hpl, hth, hat, hq, hb⟩ := FOwned.start_globals hfit hE hm₀
  rw [hgs] at hb
  clear hm₀ hE
  have hzL := K.zL_size
  have hzB := K.zL_bytes
  rw [← hS.so_eq] at hzL hzB
  rcases Site.so_ok with h | h <;> rw [h] at hzL hzB <;>
  rw [K.R.main_eq_at (by rw [← hS.so_eq, h]) (hS.so_eq.symm.trans h) (by rw [← hS.so_eq, h]) rfl,
    Counted.mainOf] <;>
  fsym [FTriple.allocStack', inv_start (wOf := K.wOf) h (hrG := hrG), inv_spawn (wOf := K.wOf),
    hS.readShared_run, inv_joins (wOf := K.wOf), wp_join (wOf := K.wOf), WP.liftMem_mul,
    hS.readShared_done, freeable_done (wOf := K.wOf), joined_free (wOf := K.wOf), QRead.of_toNat,
    K.hsw, K.R.c_init, hzB, K.R.fin_ret, readTailOf, hb]

-- one walk per layout, each within the default limit
set_option maxHeartbeats 400000 in
/-- **`rwLockSnapshotPair`'s `main`**: as `read_wp`, with both loads of `n` under one read
lock. -/
theorem At.pair_wp (hS : K.At) {σ₀ : Placement}
    {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
    (hgs : gs.length = StructSite.b) (hE : (Mem.ofGlobals σ₀ gs).Knows StructSite.env) {m₀ : Mem}
    (hm₀ : m₀ = Mem.ofGlobals σ₀ gs) (io : Io) (d : Nat) :
    (proto K.wOf).WP 0 (K.P.main io) QPair G0 { m₀ with current := 0 } d := by
  cases io
  obtain ⟨rG, hrG, ho, hpl, hth, hat, hq, hb⟩ := FOwned.start_globals hfit hE hm₀
  rw [hgs] at hb
  clear hm₀ hE
  have hzL := K.zL_size
  have hzB := K.zL_bytes
  rw [← hS.so_eq] at hzL hzB
  rcases Site.so_ok with h | h <;> rw [h] at hzL hzB <;>
  rw [K.P.main_eq_at (by rw [← hS.so_eq, h]) (hS.so_eq.symm.trans h) (by rw [← hS.so_eq, h])
      (congrArg (pairTailOf · K.Lk.lockShared K.Lk.unlockShared K.P.ret) hS.so_eq.symm),
    Counted.mainOf] <;>
  fsym [FTriple.allocStack', inv_start (wOf := K.wOf) h (hrG := hrG), inv_spawn (wOf := K.wOf),
    WP.liftMem_pure (projI (wOf := K.wOf) _ _) rfl,
    WP.liftMem_pure (objI (wOf := K.wOf) _) rfl,
    wp_lockShared (wOf := K.wOf) K.Lk hS.c_eq hS.gives rfl,
    wp_loadShare (wOf := K.wOf),
    wp_unlockShared (wOf := K.wOf) K.Lk hS.c_eq hS.gives rfl,
    inv_joins (wOf := K.wOf), wp_join (wOf := K.wOf), WP.liftMem_mul,
    freeable_done (wOf := K.wOf), joined_free (wOf := K.wOf), QPair.of_toNat, Thr.cnt_le,
    K.hsw, K.P.c_init, hzB, K.P.fin_ret, pairTailOf, hb]

/-! ## The results, for every instance

From the start memory of any globals `gs` that fit and give the lock's environment (`hE`): the
protocol is at the block after them (`site`). -/

section Results

omit [Site]

variable (env : Env) (henv : env.spawn = .available) {σ₀ : Placement} {fuel : Nat}
  {o : Nat → Nat} (io : Io) {gs : List (Array Byte × Nat × BlockKind)} (hfit : Mem.GlobalsFit gs)
  (hE : (Mem.ofGlobals σ₀ gs).Knows (K.Lk.env ⟨⟩))

include henv hfit hE

/-- **`rwLockRead` gives 2, 12 or 22 under every schedule** (every oracle `o`, every `fuel`):
the first read sees 0, 1 or 2 increments, the read after the join sees both. -/
theorem read_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o (K.R.main io) (Mem.ofGlobals σ₀ gs)).run =
      some (.ok (v, m))) : v = .ok 2 ∨ v = .ok 12 ∨ v = .ok 22 := by
  letI := K.site gs.length
  obtain ⟨_, _, hq⟩ := (proto K.wOf).run_sound env (Proto.of_available henv) K.dispatch G0
    (At.dispatch_wp ⟨rfl, K.hLk, gives⟩) (fun _ _ _ _ _ hq => hq.2)
    (by rw [Mem.ofGlobals_threads]; rfl)
    (At.read_wp ⟨rfl, K.hLk, gives⟩ hfit rfl hE rfl io) h
  exact QRead.result hq

/-- **No run of `rwLockRead` gives an error**: no data race on `n`, no deadlock, no panic, under
every schedule. -/
theorem read_safe {e : Error} : e ≠ .stackOverflow →
    (Sched.run env K.dispatch fuel o (K.R.main io) (Mem.ofGlobals σ₀ gs)).run ≠ some (.error e) :=
  letI := K.site gs.length
  (proto K.wOf).run_safe env (Proto.of_available henv) K.dispatch G0 rfl
    (At.dispatch_wp ⟨rfl, K.hLk, gives⟩)
    (fun _ _ _ _ hq => hq.2) (by rw [Mem.ofGlobals_threads]; rfl)
    (At.read_wp ⟨rfl, K.hLk, gives⟩ hfit rfl hE rfl io)

/-- **`rwLockSnapshotPair` gives 0, 11 or 22 under every schedule** (every oracle `o`, every
`fuel`): both loads are under one read lock and read one value, 0, 1 or 2 increments. -/
theorem pair_spec {v : Except ErrName (BitVec 32)} {m : Mem}
    (h : (Sched.run env K.dispatch fuel o (K.P.main io) (Mem.ofGlobals σ₀ gs)).run =
      some (.ok (v, m))) : v = .ok 0 ∨ v = .ok 11 ∨ v = .ok 22 := by
  letI := K.site gs.length
  obtain ⟨_, _, hq⟩ := (proto K.wOf).run_sound env (Proto.of_available henv) K.dispatch G0
    (At.dispatch_wp ⟨rfl, K.hLk, gives⟩) (fun _ _ _ _ _ hq => hq.2)
    (by rw [Mem.ofGlobals_threads]; rfl)
    (At.pair_wp ⟨rfl, K.hLk, gives⟩ hfit rfl hE rfl io) h
  exact QPair.result hq

/-- **No run of `rwLockSnapshotPair` gives an error**: no data race on `n`, no deadlock, no
panic, under every schedule. -/
theorem pair_safe {e : Error} : e ≠ .stackOverflow →
    (Sched.run env K.dispatch fuel o (K.P.main io) (Mem.ofGlobals σ₀ gs)).run ≠ some (.error e) :=
  letI := K.site gs.length
  (proto K.wOf).run_safe env (Proto.of_available henv) K.dispatch G0 rfl
    (At.dispatch_wp ⟨rfl, K.hLk, gives⟩)
    (fun _ _ _ _ hq => hq.2) (by rw [Mem.ofGlobals_threads]; rfl)
    (At.pair_wp ⟨rfl, K.hLk, gives⟩ hfit rfl hE rfl io)

end Results

end RwReadCode

end RwRead
end Zig
