import ZigLean.Sep.Full.Cond
import ZigLean.Sep.Full.StructRest

/-!
# The protocol of `gatePair`, once for every layout and every implementation

`gatePair` (`examples/sync`, Zig 0.16.0 and 0.17.1 `std.Io`): `main` spawns two waiters
(`gateWaiter`) on a `Gate` with a mutex, a condition (state and epoch), a count `n` and a flag
`open`. Each waiter locks the mutex, waits on the condition until `open`, adds 1 to `n` and
unlocks. `main` opens the gate (`gateOpen`: `open = true` under the mutex, then one
`broadcast`), joins both waiters and reads `n` (after the joins, without the mutex): 2. If the
second spawn fails, `main` opens the gate, joins the first waiter and returns the error.

This file is the protocol of that program for every layout (`Layout`) and every implementation
of the two sync objects (`MutexImpl`, `CondImpl`): the proof uses only their contracts.

- **Ghost values** (`Gh = FLG × X`): the lock's part (`FLG`), and `X`: the thread's place in the
  program (`Ph`), its place in the condition's code (`CPh`) and, for `main` inside its
  `broadcast`, the call snapshot's size (`sz`). A waiter is `wl` for the whole loop of the
  condition (the condition's place says where it is inside `wait`), as `main` of `handoff`.
- **The lock** (`L`, `FLock.prod`): the mutex owns `n` and `open`, whose values follow from the
  places (`nOf`: the waiters past their increment; `Ph.hasOpen`: `main` past its store).
- **The condition** (`C`): its words are in the protocol's rest with `io` (read-shared); its
  invariant (`FCond.Inv`) is part of `U`. Only `main` in its `broadcast` signals (`FCond.sx`).
- **The rest `U`** (the obligations of `CondImpl.wait_wp` and `broadcast_wp`):
  - `hent`: a thread in the condition's critical code is a waiter that read `open = false`, so
    `main` is before its lock in `gateOpen` (`ent`); hence no registration after `open`.
  - `hroom`: at most the two waiters are registered (`nreg_le`).
  - the window (`Fits.win`): the epoch has its first write until `main`'s broadcast (`ep1`), and
    its writes, `main`'s pending `epoch += 1` and `2 * waiters - signals` add up to at most 5
    (`epB`): each `epoch += 1` follows a post of its own (`FCond.SigStep.inc_fresh`), a post
    lowers `waiters - signals`, and only a registration, before the broadcast, raises the sum.
  - the broadcast's post (`FCond.SigPost.sated`): the state's first write and every registration
    happened before `main` by its call (`reg`: a registration is made holding the mutex, before
    `main`'s lock; `hold`: `main` holds the mutex from its lock to its store of `open`), so the
    newest registration is `hseen`; no registration follows it, nor the call snapshot (`snap`):
    at the return `signals = waiters` (`sat`), which the waiters' consumes keep.
  - `hlive`: a registered waiter that sleeps with no signal is no deadlock: `main` has not
    broadcast (else `sat`), so it neither ended nor joins, and it sleeps at most at the mutex.
-/

namespace Zig
namespace Gate

open Conc Conc.Proto Full Full.FAssn

/-- The `Gate`'s layout: its size and alignment, the length of the `io` prefix (`0` when there is
none), the offsets of the mutex, the condition's state (its epoch follows), `n` and `open`; the
mutex's contended value `c`. -/
structure Layout where
  size : Nat
  align : Nat
  io : Nat
  mo : Nat
  so : Nat
  no : Nat
  oo : Nat
  c : Nat
  c_ok : c = 1 ∨ c = 2 ∨ c = 3
  /-- The parts are in this order, 4-aligned, and in the `Gate`. -/
  ok : io ≤ mo ∧ mo + 4 ≤ so ∧ so + 8 ≤ no ∧ no + 4 ≤ oo ∧ oo + 1 ≤ size ∧
    mo % 4 = 0 ∧ so % 4 = 0 ∧ no % 4 = 0 ∧ 0 < align ∧ 4 ∣ align
  /-- The `Gate` fits a `usize`, so its words' offsets tell their futex keys apart. -/
  fits : size < 2 ^ 64

namespace Layout

variable (Lo : Layout)

/-- The condition's state and its epoch. -/
def WS : Word 32 4 := { b := 0, o := Lo.so }
def WE : Word 32 4 := { b := 0, o := Lo.so + 4 }

/-- The bytes of the two condition words: `so .. so + 8`. -/
def CW (l : Zig.Loc) : Prop := l.1 = 0 ∧ Lo.so ≤ l.2 ∧ l.2 < Lo.so + 8

instance (l : Zig.Loc) : Decidable (Lo.CW l) := by unfold CW; infer_instance

/-- The `Gate` as a struct on the stack whose condition words are in the protocol's rest
(`StructLo`, `ZigLean/Sep/Full/StructRest.lean`). -/
def st : StructLo where
  size := Lo.size
  align := Lo.align
  io := Lo.io
  W := Lo.CW
  w_in l h := ⟨h.1, by have := Lo.ok; have := h.2.2; omega⟩

end Layout

/-- Where a thread is in the program (module doc). -/
inductive Ph where
  | none
  /-- `main` before its first spawn. -/
  | pre
  /-- `main` after its first spawn, at its second. -/
  | one
  /-- `main` after its spawns, before (or in) its lock in `gateOpen`. -/
  | run
  /-- `main` holds the mutex, before its store of `open`. -/
  | hl
  /-- `main` stored `open = true` (until its unlock). -/
  | opn
  /-- `main` after its unlock, before its `broadcast`. -/
  | out
  /-- `main` in its `broadcast`. -/
  | bc
  /-- `main` after its `broadcast`: its joins and its read of `n`. -/
  | jn
  /-- A waiter before (or in) its lock. -/
  | lk
  /-- A waiter in its loop: it holds the mutex, or it is in the condition's `wait`. -/
  | wl
  /-- A waiter stored `n + 1` (until its end). -/
  | cnt
  /-- A waiter at its end. -/
  | fin
  deriving DecidableEq

namespace Ph

/-- `main`'s places. -/
def isMain : Ph → Bool
  | .pre | .one | .run | .hl | .opn | .out | .bc | .jn => true
  | _ => false

/-- A waiter's places. -/
def isKid : Ph → Bool
  | .lk | .wl | .cnt | .fin => true
  | _ => false

/-- `main` is before its lock in `gateOpen`: no waiter has read `open = true`. -/
def preLock : Ph → Bool
  | .pre | .one | .run => true
  | _ => false

/-- `main` stored `open`. -/
def hasOpen : Ph → Bool
  | .opn | .out | .bc | .jn => true
  | _ => false

/-- `main` is in or after its `broadcast`. -/
def bcd : Ph → Bool
  | .bc | .jn => true
  | _ => false

/-- A waiter counted itself. -/
def counted : Ph → Bool
  | .cnt | .fin => true
  | _ => false

end Ph

/-- A thread's places (module doc). `sz` is `main`'s call snapshot inside its `broadcast`: the
number of the state's writes at the call; `jd` is the number of `main`'s joins done (the joined
waiters are `1 .. jd`). -/
structure X where
  ph : Ph := .none
  c : CPh := .out
  sz : Option Nat := none
  jd : Nat := 0

abbrev Gh := FLG × X

variable (Lo : Layout)

/-- `n`, from the waiters' places. -/
def nOf (Y : ThreadId → X) : Nat :=
  (if (Y 1).ph.counted then 1 else 0) + (if (Y 2).ph.counted then 1 else 0)

/-- The mutex's resource: `n` and `open`, from the places. -/
def R (Y : ThreadId → X) : FAssn :=
  up (pts (sPtr.add Lo.no) 4 (BitVec.ofNat 32 (nOf Y))) ⋆
    up (pts (sPtr.add Lo.oo) 1 (Y 0).ph.hasOpen)

/-- The mutex. -/
abbrev L : FLock Gh := FLock.prod 0 Lo.mo (R Lo) Lo.c Lo.c_ok

/-- The condition: its place is `X.c`; `main` in its `broadcast` signals. -/
def C : FCond Gh where
  S := Lo.WS
  Ep := Lo.WE
  ep_b := rfl
  ep_o := rfl
  ph g := g.2.c
  set g p := (g.1, { g.2 with c := p })
  ph_set _ _ := rfl
  set_set _ _ _ := rfl
  set_self _ := rfl
  sx g := g.2.ph = .bc
  sx_set _ _ := Iff.rfl

/-- The threads that run the lock's code: out of the condition's busy code (`CPh.busy`), and not
`main` between its lock and its store of `open` (`U.hold`). -/
def ok (g : Gh) : Prop := (g.2.c).busy = false ∧ g.2.ph ≠ .hl

/-- Thread `u` is a waiter that `main` spawned: at a waiter's place, and at its end once `main`
joined it. -/
def Kid (Y : ThreadId → X) (m : Mem) (u : ThreadId) : Prop :=
  ∃ j, m.threads[u]? = some { spawner := 0, joined := j } ∧ (Y u).ph.isKid ∧
    (j = true → (Y u).ph = .fin)

/-- The threads: `main` alone before its spawns, with the first waiter at its second spawn, and
with both after it (a spawn does not fail: the protocol is not `spawnFails`, so the program's
error paths are not reached). -/
def Shape (Y : ThreadId → X) (m : Mem) : Prop :=
  m.threads[0]? = some { spawner := 0, joined := true } ∧
  ((m.threads.size = 1 ∧ Y 0 = { ph := .pre } ∧ ∀ u, 1 ≤ u → Y u = {}) ∨
   (m.threads.size = 2 ∧ (Y 0).ph = .one ∧ Kid Y m 1 ∧ ∀ u, 2 ≤ u → Y u = {}) ∨
   (m.threads.size = 3 ∧ (Y 0).ph.isMain ∧ (Y 0).ph ≠ .pre ∧ (Y 0).ph ≠ .one ∧ Kid Y m 1 ∧
    Kid Y m 2 ∧ ∀ u, 3 ≤ u → Y u = {}))

/-- The rest of the invariant (module doc). -/
structure U (G : ThreadId → Gh) (rX : Res) (m : Mem) : Prop where
  shape : Shape (fun u => (G u).2) m
  io : ReadShared Lo.st.IoR m
  rest : Lo.st.Rest rX m
  blk : Lo.st.BlkOk m
  ws : Lo.WS.Ok m
  we : Lo.WE.Ok m
  cinv : (C Lo).Inv (L Lo) G m
  /-- `main` does not wait at the condition. -/
  places : ((G 0).2.c).waits = false
  /-- `main` holds the mutex before its store of `open`. -/
  hold : (G 0).2.ph = .hl → (G 0).1.ph = .holds
  /-- Until `main` broadcasts, the epoch has its first write. -/
  ep1 : (G 0).2.ph.bcd = false → (Lo.WE.hist m).size = 1
  /-- The epoch's writes are bounded (the window, `Fits.win`): the epoch's writes, `main`'s
  pending `epoch += 1` (at `inc`, after its post) and `2 * waiters - signals` add up to at most 5.
  A post lowers `waiters - signals` as much as it raises the pending count, an `epoch += 1` moves
  one from the pending count to the writes, a consume lowers `waiters`; only a registration
  raises the sum, and it happens before the broadcast, when the epoch has its one write and at
  most the two waiters are registered. -/
  epB : (Lo.WE.hist m).size + (if ((G 0).2.c).incQ.isSome then 1 else 0) +
    (2 * FCond.wOf ((C Lo).lastS m) - FCond.sOf ((C Lo).lastS m)) ≤ 5
  /-- A thread in the condition's critical code: `main` is before its lock in `gateOpen`. -/
  ent : ∀ u, ((G u).2.c).crit → (G 0).2.ph.preLock
  /-- Until `main`'s `broadcast`, every registration (a state write that raises `waiters`) and
  the state's first write happened before `main`, or `main` is before its lock and the write
  happened before the mutex's holder or its release. A write that registers no waiter (a
  waiter's consume) need not have: the broadcast's `hseen` takes the newest registration. -/
  reg : (G 0).2.ph.bcd = false → ∀ j < ((C Lo).S.hist m).size,
    (j = 0 ∨ FCond.wOf ((C Lo).S.hist m)[j - 1]! < FCond.wOf ((C Lo).S.hist m)[j]!) →
    VClock.le ((C Lo).S.hist m)[j]!.clock (m.clocks[0]!) = true ∨
    ((G 0).2.ph.preLock ∧ ((∃ u, (G u).1.ph = .holds ∧
        VClock.le ((C Lo).S.hist m)[j]!.clock (m.clocks[u]!) = true) ∨
      (L Lo).Before m ((C Lo).S.hist m)[j]!.clock))
  /-- Inside its `broadcast`, `main`'s call snapshot `n`: no registration from its newest write
  on (the history fact of `FCond.SigPost.sated`). -/
  snap : ∀ n, (G 0).2.sz = some n → (G 0).2.ph = .bc ∧ 0 < n ∧
    ∀ p, n - 1 ≤ p → p + 1 < ((C Lo).S.hist m).size →
      FCond.wOf ((C Lo).S.hist m)[p + 1]! ≤ FCond.wOf ((C Lo).S.hist m)[p]!
  /-- After `main`'s `broadcast`, every registered waiter has its signal. -/
  sat : (G 0).2.ph = .jn → (C Lo).Sated m
  /-- A thread waits only at the mutex or at the epoch. -/
  q : ∀ w ∈ m.waiters, w.2 = (L Lo).key m ∨ w.2 = Lo.WE.key m
  /-- A thread in the condition's code is a waiter in its loop or `main` in its `broadcast`. -/
  xc : ∀ u, (G u).2.c ≠ .out → (G u).2.ph = .wl ∨ (u = 0 ∧ (G u).2.ph = .bc)
  /-- The joined waiters are the first `jd` (`main`'s joins done): the join of each is valid
  (`Thread.joinValid`). -/
  jn : ∀ u, joinedB m u = true ↔ 1 ≤ u ∧ u ≤ (G 0).2.jd
  /-- A joined waiter's clock is below `main`'s: it takes no step (`FCond.prim_step_unjoined`,
  `FLock.Inv.ht`), so `main` takes the mutex's free resource at its last join
  (`FLock.Inv.take`). -/
  jc : ∀ u, joinedB m u = true → VClock.le (m.clocks[u]!) (m.clocks[0]!) = true

variable {Tgt : Type}

/-- The protocol, in strict mode; `kidOf` reads a waiter's argument from a spawn target. -/
def proto (kidOf : Tgt → Option Ptr) : Proto Tgt Gh where
  inv G m := ∃ rX, (L Lo).Inv G rX m ∧ U Lo G rX m
  init tgt g := kidOf tgt = some sPtr ∧ ∃ rp, plain rp ∧ g = (⟨.out, rp, rnil⟩, { ph := .lk })
  fin g := g.1.ph = .gone ∧ g.2 = { ph := .fin } ∧ ∀ l, g.1.part.shared l = none
  strict := true
  joins g := g.1.ph = .out ∧ g.2.ph = .jn ∧ g.2.c = .out

/-- `main`'s post: the result, and every thread joined. -/
def QM : Except ErrName (BitVec 32) → (ThreadId → Gh) → Mem → Nat → Prop :=
  fun v _ m _ => v = .ok 2 ∧ joinedAll 0 m

/-! ## The words and the mutex -/

namespace Layout

theorem ws_cw {l : Zig.Loc} (h : Lo.WS.In l) : Lo.CW l := by
  obtain ⟨h1, h2, h3⟩ := h; exact ⟨h1, h2, by simp [WS] at h3; omega⟩

theorem we_cw {l : Zig.Loc} (h : Lo.WE.In l) : Lo.CW l := by
  obtain ⟨h1, h2, h3⟩ := h; exact ⟨h1, by simp [WE] at h2; omega, by simp [WE] at h3; omega⟩

/-- A byte of the two words is in one of them. -/
theorem cw_cases {l : Zig.Loc} (h : Lo.CW l) : Lo.WS.In l ∨ Lo.WE.In l := by
  obtain ⟨h1, h2, h3⟩ := h
  by_cases a : l.2 < Lo.so + 4
  · exact .inl ⟨h1, h2, a⟩
  · exact .inr ⟨h1, by simp [WE]; omega, by simp [WE]; omega⟩

end Layout

/-- The epoch's and the mutex's words have two futex keys (one block, two offsets below the
`Gate`'s size, `Mem.wordKey_ne_off`). -/
theorem weKey_ne (m : Mem) : Lo.WE.key m ≠ (L Lo).key m := by
  have := Lo.ok; have := Lo.fits
  exact Mem.wordKey_ne_off (by show Lo.so + 4 ≠ Lo.mo; omega)
    (by show Lo.so + 4 < Lo.mo + 2 ^ 64; omega)
    (by show Lo.mo < Lo.so + 4 + 2 ^ 64; omega) false false

theorem apS : Lo.WS.ApartL (L Lo).toLockWord :=
  .inr (.inl (by have := Lo.ok; simp [Layout.WS, L, FLock.prod]; omega))
theorem apE : Lo.WE.ApartL (L Lo).toLockWord :=
  .inr (.inl (by have := Lo.ok; simp [Layout.WE, L, FLock.prod]; omega))

/-- A byte of the two words is not the mutex's. -/
theorem cw_notL {l : Zig.Loc} (h : Lo.CW l) : ¬ (L Lo).In l := fun ⟨_, h2, h3⟩ => by
  have := Lo.ok; obtain ⟨-, h5, -⟩ := h; simp [L, FLock.prod] at h2 h3; omega

/-- The access `e` of the mutex's word is not to `io`. -/
theorem io_notL {e : FootprintEntry} (h : e.off = (L Lo).o) : ¬ Lo.st.IoR e := fun ⟨_, _, h2⟩ => by
  have := Lo.ok; simp [L, FLock.prod, Layout.st] at h h2; omega

/-- One of the two condition words. -/
def Two (W : Word 32 4) : Prop := W = Lo.WS ∨ W = Lo.WE

variable {Lo}

theorem two_cw {W : Word 32 4} (h : Two Lo W) : ∀ l, W.In l → Lo.CW l := by
  rcases h with rfl | rfl
  · exact fun _ => Lo.ws_cw
  · exact fun _ => Lo.we_cw

theorem two_apart {W W' : Word 32 4} (h : Two Lo W) (h' : Two Lo W') :
    W' = W ∨ ∀ l, W'.In l → ¬ W.In l := by
  rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;>
    first
      | exact .inl rfl
      | exact .inr fun l ⟨_, a, b⟩ ⟨_, c, d⟩ => by
          simp only [Layout.WS, Layout.WE] at a b c d; omega

/-! ## `U` over the steps that keep the places -/

/-- **`U` after a step that keeps the threads' places (`ph`, `c`, `sz`) and the state's and the
epoch's writes**: the fields that read only these carry over. The step gives the others, with
`reg` at the old places for the new clocks, holders and release. -/
theorem U.congrHist {G G' : ThreadId → Gh} {rX rX' : Res} {m m' : Mem} (hu : U Lo G rX m)
    (hX : ∀ u, (G' u).2 = (G u).2)
    (hhS : Lo.WS.hist m' = Lo.WS.hist m) (hhE : Lo.WE.hist m' = Lo.WE.hist m)
    (shape : Shape (fun u => (G' u).2) m') (io : ReadShared Lo.st.IoR m')
    (rest : Lo.st.Rest rX' m') (blk : Lo.st.BlkOk m') (ws : Lo.WS.Ok m') (we : Lo.WE.Ok m')
    (cinv : (C Lo).Inv (L Lo) G' m')
    (hold : (G 0).2.ph = .hl → (G' 0).1.ph = .holds)
    (reg : (G 0).2.ph.bcd = false → ∀ j < ((C Lo).S.hist m).size,
      (j = 0 ∨ FCond.wOf ((C Lo).S.hist m)[j - 1]! < FCond.wOf ((C Lo).S.hist m)[j]!) →
      VClock.le ((C Lo).S.hist m)[j]!.clock (m'.clocks[0]!) = true ∨
      ((G 0).2.ph.preLock ∧ ((∃ u, (G' u).1.ph = .holds ∧
          VClock.le ((C Lo).S.hist m)[j]!.clock (m'.clocks[u]!) = true) ∨
        (L Lo).Before m' ((C Lo).S.hist m)[j]!.clock)))
    (q : ∀ w ∈ m'.waiters, w.2 = (L Lo).key m' ∨ w.2 = Lo.WE.key m')
    (hth : m'.threads = m.threads)
    (jc : ∀ u, joinedB m u = true → VClock.le (m'.clocks[u]!) (m'.clocks[0]!) = true) :
    U Lo G' rX' m' := by
  have hS : (C Lo).S.hist m' = (C Lo).S.hist m := hhS
  have hL : (C Lo).lastS m' = (C Lo).lastS m := FCond.lastS_congr hS
  have hj : ∀ u, joinedB m' u = joinedB m u := fun u => by unfold joinedB; rw [hth]
  refine ⟨shape, io, rest, blk, ws, we, cinv, by rw [hX 0]; exact hu.places,
    fun h => by rw [hX 0] at h; exact hold h,
    fun h => by rw [hX 0] at h; rw [hhE]; exact hu.ep1 h,
    by rw [hX 0, hhE, hL]; exact hu.epB,
    fun u h => by rw [hX u] at h; rw [hX 0]; exact hu.ent u h,
    fun h => by rw [hX 0] at h ⊢; rw [hS]; exact reg h,
    fun n h => by
      rw [hX 0] at h ⊢; rw [hS]; exact hu.snap n h,
    fun h => by rw [hX 0] at h; exact (FCond.Sated.congr hS).mpr (hu.sat h), q,
    fun u h => by rw [hX u] at h ⊢; exact hu.xc u h,
    fun u => by rw [hj, hX 0]; exact hu.jn u, fun u h => jc u (by rw [← hj]; exact h)⟩

/-- **A joined waiter's clock stays below `main`'s** over a step of a thread `t` that was not
joined, which changes only `t`'s clock and does not lower `main`'s. -/
theorem U.jc_step {G : ThreadId → Gh} {rX : Res} {m m' : Mem} {t : ThreadId} (hu : U Lo G rX m)
    (ht : joinedB m t = false) (hoth : ∀ u, u ≠ t → m'.clocks[u]! = m.clocks[u]!)
    (h0 : VClock.le (m.clocks[0]!) (m'.clocks[0]!) = true) :
    ∀ u, joinedB m u = true → VClock.le (m'.clocks[u]!) (m'.clocks[0]!) = true := fun u hj => by
  have hne : u ≠ t := fun e => by subst e; rw [ht] at hj; cases hj
  rw [hoth u hne]; exact VClock.le_trans (hu.jc u hj) h0

/-- `U.jc_step` over a framed native step of the current thread. -/
theorem U.jc_fstep {G : ThreadId → Gh} {rX : Res} {m m' : Mem} {hF hR : Heap} (hu : U Lo G rX m)
    (hs : FStepIn hF m m' hR) (ht : joinedB m m.current = false) :
    ∀ u, joinedB m u = true → VClock.le (m'.clocks[u]!) (m'.clocks[0]!) = true :=
  hu.jc_step ht hs.others (hs.clock 0)

/-- **A step of the lock's code keeps `U`** (`FLock.Fits.stable`). -/
theorem stable (G : ThreadId → Gh) (rX : Res) (m m' : Mem) (t : ThreadId) (p : LPh) (h : Res)
    (hok : ok (G t)) (hn : ((L Lo).ph (G t)).next p = true) (hi : (L Lo).Inv G rX m)
    (hu : U Lo G rX m) (hs : (L Lo).Step t m m')
    (hrel : (L Lo).ph (G t) = .holds → p ≠ .holds → (L Lo).Before m' (m.clocks[t]!))
    (_ : (L Lo).Transfer G rX m m' t p h) : U Lo (upd G t ((L Lo).set (G t) p h)) rX m' := by
  have hna := LPh.ne_away_of_next hn
  have hX : ∀ u, (upd G t ((L Lo).set (G t) p h) u).2 = (G u).2 :=
    fun u => congrFun (FLock.snd_set G t p h) u
  obtain ⟨hwS, hhS⟩ := hu.ws.lockStep hs (apS Lo)
  obtain ⟨hwE, hhE⟩ := hu.we.lockStep hs (apE Lo)
  refine hu.congrHist hX hhS hhE ?_ (fun e he hr => ?_)
    (hu.rest.congr fun l hl => hs.heap (cw_notL Lo hl)) (StructLo.BlkOk.lstep rfl hu.blk hs)
    hwS hwE (hu.cinv.lstep hu.ws hu.we (apS Lo) (apE Lo) (weKey_ne Lo m) hok.1 hna (fun _ _ _ => rfl) hs)
    (fun hh => ?_) (fun h0 j hj hr => ?_) (fun w hw => ?_) hs.threads
    (hu.jc_step (hi.ht (LPh.ne_gone_of_next hn)).2 hs.others (hs.clocks 0))
  · have : (fun u => (upd G t ((L Lo).set (G t) p h) u).2) = fun u => (G u).2 := funext hX
    rw [this]; unfold Shape Kid at *; rw [hs.threads]; exact hu.shape
  · rcases hs.fp e he with h' | ⟨-, ho', -⟩
    · rcases hu.io e h' hr with ⟨hk, h''⟩ | h''
      · exact .inl ⟨hk, hs.someLe h''⟩
      · exact .inr (hs.allLe h'')
    · exact absurd hr (io_notL Lo ho')
  · -- `main` at `hl` runs no lock code (`ok`)
    by_cases et : t = 0
    · subst et; exact absurd hh hok.2
    · rw [upd_ne _ _ (Ne.symm et)]; exact hu.hold hh
  · rcases hu.reg h0 j hj hr with h' | ⟨hlk, h'⟩
    · exact .inl (VClock.le_trans h' (hs.clocks 0))
    · refine .inr ⟨hlk, ?_⟩
      rcases h' with ⟨u, hh, hle⟩ | hb
      · by_cases htu : u = t
        · subst htu
          by_cases hp : p = .holds
          · subst hp
            exact .inl ⟨u, by rw [upd_self]; rfl, VClock.le_trans hle (hs.clocks u)⟩
          · exact .inr (LockWord.before_le (hrel hh hp) hle)
        · exact .inl ⟨u, by rw [upd_ne _ _ htu]; exact hh, VClock.le_trans hle (hs.clocks u)⟩
      · exact .inr (hs.before _ hb)
  · rw [hs.key, hu.we.key_of_addrs hs.addrs]
    by_cases hl : w.2 = (L Lo).key m
    · exact .inl hl
    · exact hu.q w ((hs.waiters_mem w hl).mp hw)

/-- A stop keeps `U`: it reads no current thread. -/
theorem atStop {G : ThreadId → Gh} {rX : Res} {m : Mem} (t : ThreadId) (hu : U Lo G rX m) :
    U Lo G rX { m with current := t } :=
  have wordOk : ∀ W : Word 32 4, W.Ok m → W.Ok { m with current := t } :=
    fun _ hw => (hw.fields_native (m' := { m with current := t })
      rfl rfl rfl rfl (fun _ => VClock.le_refl _)).1
  ⟨hu.shape, hu.io, hu.rest, hu.blk, wordOk _ hu.ws, wordOk _ hu.we,
    hu.cinv.stay (m' := { m with current := t }) rfl rfl rfl rfl rfl (fun _ hw _ => hw)
      (fun _ _ h => h) (Nat.le_refl _) (fun _ => VClock.le_refl _),
    hu.places, hu.hold, hu.ep1, hu.epB, hu.ent, hu.reg, hu.snap, hu.sat, hu.q, hu.xc, hu.jn,
    hu.jc⟩

/-! ## A step of a thread on its own part -/

/-- The words' cells are live. -/
theorem cw_live {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U Lo G rX m) {l : Zig.Loc}
    (hl : Lo.CW l) : m.heap l ≠ none := by
  rcases Lo.cw_cases hl with h | h
  · exact hu.ws.cellIn h
  · exact hu.we.cellIn h

/-- Transport `U` over a native framed step that keeps the places, the words' validity and
their writes. -/
theorem U_frame_native {G : ThreadId → Gh} {rX rX' : Res} {m m' : Mem} {t : ThreadId} {g : Gh}
    {hF : Heap} (hu : U Lo G rX m) (hs : FStepIn hF m m')
    (hio : ∀ x, x < Lo.io → hF (0, x) ≠ none)
    (hwL : ∀ x, (L Lo).o ≤ x → x < (L Lo).o + 4 → hF ((L Lo).b, x) ≠ none)
    (hok : ∀ i l, (L Lo).Loc m i l → l.len = 4) (hrest : Lo.st.Rest rX' m')
    (hbk : Lo.st.BlkOk m') (hwS : Lo.WS.Ok m') (hwE : Lo.WE.Ok m')
    (hhS : Lo.WS.hist m' = Lo.WS.hist m) (hhE : Lo.WE.hist m' = Lo.WE.hist m)
    (hX : g.2 = (G t).2) (hph : g.1.ph = (G t).1.ph)
    (hjc : ∀ u, joinedB m u = true → VClock.le (m'.clocks[u]!) (m'.clocks[0]!) = true) :
    U Lo (upd G t g) rX' m' := by
  have hX' : ∀ u, (upd G t g u).2 = (G u).2 := fun u => by
    by_cases e : u = t
    · subst e; rw [upd_self, hX]
    · rw [upd_ne _ _ e]
  have hP' : ∀ u, (upd G t g u).1.ph = (G u).1.ph := fun u => by
    by_cases e : u = t
    · subst e; rw [upd_self, hph]
    · rw [upd_ne _ _ e]
  have hkE : Lo.WE.key m' = Lo.WE.key m := hu.we.key_of_addrs hs.addrs
  obtain ⟨_, hb₀, -⟩ := hu.blk
  have hkL : (L Lo).key m' = (L Lo).key m := (L Lo).key_of_addrs hs.addrs hb₀
  refine hu.congrHist hX' hhS hhE ?_ (fun e he hr => ?_) hrest hbk hwS hwE
    (hu.cinv.other (t := t) (g' := g) (congrArg (·.c) hX) (fun _ => hph)
      (fun _ h => by show g.1.ph = _; rw [hph]; exact h)
      (fun h => by show g.2.ph = .bc; rw [hX]; exact h) hhS hhE hkE hkL (by rw [hs.waiters])
      (fun w hw _ => .inl (by rw [hs.waiters] at hw; exact hw))
      (fun _ _ _ h => by rw [hs.woken]; exact h) (Nat.le_of_eq (by rw [hs.threads])) hs.clock)
    (fun h => by rw [hP' 0]; exact hu.hold h) (fun h0 j hj hr => ?_)
    (fun w hw => by rw [hs.waiters] at hw; rw [hkL, hkE]; exact hu.q w hw) hs.threads hjc
  · have : (fun u => (upd G t g u).2) = fun u => (G u).2 := funext hX'
    rw [this]; unfold Shape Kid at *; rw [hs.threads]; exact hu.shape
  · rcases hs.fp e he with ⟨e₀, he₀, hn⟩ | ⟨-, hnt, -⟩
    · obtain ⟨-, hb, hk, ho, hl, hc⟩ := hn
      rcases hu.io e₀ he₀ ⟨hb.symm.trans hr.1, by have := hr.2.1; omega,
        by have := hr.2.2; omega⟩ with ⟨hk', h''⟩ | h''
      · exact .inl ⟨hk.trans hk', Conc.someLe_mono hs.threads (fun u _ => hs.clock u)
          (LockWord.someLe_le hc h'')⟩
      · exact .inr (Conc.allLe_mono hs.threads (fun u _ => hs.clock u)
          fun u hu => VClock.le_trans hc (h'' u hu))
    · refine absurd ⟨e.off, Nat.le_refl _, by have := hr.2.1; omega, ?_⟩ hnt.empty
      rw [hr.1]; exact hio _ hr.2.2
  · rcases hu.reg h0 j hj hr with h' | ⟨hlk, h'⟩
    · exact .inl (VClock.le_trans h' (hs.clock 0))
    · refine .inr ⟨hlk, ?_⟩
      rcases h' with ⟨u, hh, hle⟩ | hb
      · exact .inl ⟨u, by rw [hP']; exact hh, VClock.le_trans hle (hs.clock u)⟩
      · obtain ⟨i, l, hl, hle⟩ := hb
        obtain ⟨j, hl'⟩ := (LockWord.loc_fstep (L := (L Lo).toLockWord) hs hwL hok l).mpr ⟨i, hl⟩
        exact .inr ⟨j, l, hl', hle⟩

/-- **A step of `t` on its own part keeps `U`** (an `FStepIn` that keeps the mutex's word and the
rest, `FLock.Inv.wp_liftM`), with `t`'s new ghost value `g` at the same places; the lock's
invariant after it pins the `Gate`. -/
theorem U_stepIn {G G₀ G' : ThreadId → Gh} {rX : Res} {m m' : Mem} {t : ThreadId} {g : Gh}
    (hu : U Lo G rX m) (hi : (L Lo).Inv G₀ rX m)
    (hs : FStepIn (rsum ((L Lo).wordR m) rX).heap.erase m m') (hi' : (L Lo).Inv G' rX m')
    (hX : g.2 = (G t).2) (hph : g.1.ph = (G t).1.ph) (hj : joinedB m m.current = false) :
    U Lo (upd G t g) rX m' := by
  have hcs := StructLo.cells_same hu.blk hi' hu.rest
  have facts : ∀ (W : Word 32 4), (∀ l, W.In l → Lo.CW l) → W.Ok m →
      W.Ok m' ∧ W.hist m' = W.hist m := by
    intro W hW hw
    have hcover : ∀ l, W.In l → (rsum ((L Lo).wordR m) rX).heap.erase l ≠ none :=
      fun l hl => StructLo.frame_rest (StructLo.rest_W hu.rest (fun _ => cw_live hu) (hW l hl))
    have hnorm : ∀ l, W.In l → (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm := by
      intro l hl
      rw [hcs l (hW l hl)]
    exact ⟨hw.fstep hs hcover hnorm, Word.hist_fstep hw hs hcover hnorm⟩
  obtain ⟨hwS, hhS⟩ := facts _ (fun _ => Lo.ws_cw) hu.ws
  obtain ⟨hwE, hhE⟩ := facts _ (fun _ => Lo.we_cw) hu.we
  exact U_frame_native hu hs
    (fun x hx => StructLo.frame_rest (by simpa [FHeap.erase] using StructLo.rest_io hu.rest hx))
    (fun x h1 h2 => StructLo.frame_word hi h1 h2)
    (fun i l hl => (hi.w.loc.ok i l hl).1)
    (hu.rest.congr hcs) (StructLo.blk_of hi' hu.rest) hwS hwE hhS hhE hX hph (hu.jc_fstep hs hj)

/-- Transport an own-part step that keeps the word's cells (up to `Cell.norm`). -/
theorem U_own_native {G : ThreadId → Gh} {rY : Res} {m m' : Mem} {t : ThreadId} {g : Gh}
    {W : Word 32 4} (hW2 : Two Lo W)
    (hu : U Lo G (rsum (W.cellsR m) rY) m) (hi : (L Lo).Inv G (rsum (W.cellsR m) rY) m)
    (hY : ∀ l, W.In l → rY.heap l = none)
    (hs : FStepIn (rsum ((L Lo).wordR m) (rsum (W.cellsR m) rY)).heap.erase m m')
    (hcW : ∀ l, W.In l → (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm)
    (hi' : (L Lo).Inv (upd G t g) (rsum (W.cellsR m') rY) m')
    (hX : g.2 = (G t).2) (hph : g.1.ph = (G t).1.ph)
    (hjc : ∀ u, joinedB m u = true → VClock.le (m'.clocks[u]!) (m'.clocks[0]!) = true) :
    U Lo (upd G t g) (rsum (W.cellsR m') rY) m' := by
  have hWb := two_cw hW2
  obtain ⟨rIO, hIO, hIOoff, hrX⟩ := hu.rest
  have hg : rY.gh = rIO.gh := by
    have := congrArg Res.gh hrX; simpa [cellsAt, Word.cellsR] using this
  have hbk' := StructLo.blk_ofG hi' hIO (by simp [cellsAt, Word.cellsR, hg])
  have hcs : ∀ l, Lo.CW l → ¬ W.In l → m'.heap l = m.heap l := by
    rintro ⟨b, x⟩ hl hw
    obtain ⟨h0, h1, h2⟩ := hl
    simp only at h0 h1 h2; subst h0
    refine StructLo.cell_eq hu.blk hbk' hi' (show x < Lo.size by have := Lo.ok; omega) ?_
    have := congrFun (congrArg Res.heap hrX) (0, x)
    simp only [FHeap.union_apply] at this ⊢
    rw [cellsAt_none hw, Option.none_or] at this ⊢
    rw [this, cellsAt_of (W := Lo.st.W) (l := (0, x)) ⟨rfl, h1, h2⟩,
      hIOoff (0, x) ⟨rfl, h1, h2⟩, Option.or_none]
  have hrest := StructLo.Rest.step (S := Lo.st) hWb ⟨rIO, hIO, hIOoff, hrX⟩ rfl hY hcs
  have facts : ∀ W', Two Lo W' → W'.Ok m' ∧ W'.hist m' = W'.hist m := by
    intro W' hW'
    have hw : W'.Ok m := by
      rcases hW' with rfl | rfl
      · exact hu.ws
      · exact hu.we
    have hcover : ∀ l, W'.In l →
        (rsum ((L Lo).wordR m) (rsum (W.cellsR m) rY)).heap.erase l ≠ none :=
      fun l hl => StructLo.frame_rest
        (StructLo.rest_W hu.rest (fun _ => cw_live hu) (two_cw hW' l hl))
    have hnorm : ∀ l, W'.In l → (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm := by
      rcases two_apart hW2 hW' with rfl | hap
      · exact hcW
      · intro l hl
        rw [hcs l (two_cw hW' l hl) (hap l hl)]
    exact ⟨hw.fstep hs hcover hnorm, Word.hist_fstep hw hs hcover hnorm⟩
  obtain ⟨hwS, hhS⟩ := facts _ (.inl rfl)
  obtain ⟨hwE, hhE⟩ := facts _ (.inr rfl)
  exact U_frame_native hu hs
    (fun x hx => StructLo.frame_rest (by simpa [FHeap.erase] using StructLo.rest_io hu.rest hx))
    (fun x h1 h2 => StructLo.frame_word hi h1 h2)
    (fun i l hl => (hi.w.loc.ok i l hl).1) hrest hbk' hwS hwE hhS hhE hX hph hjc

/-! ## The threads' places -/

/-- The threads' shape after a step that keeps every program place and the `X` of a thread that
is not running yet (or `main` before its spawns). -/
theorem Shape.congr {Y Y' : ThreadId → X} {m m' : Mem} (h : Shape Y m)
    (hth : m'.threads = m.threads) (hph : ∀ u, (Y' u).ph = (Y u).ph)
    (hfr : ∀ u, Y u = {} ∨ Y u = { ph := .pre } → Y' u = Y u) : Shape Y' m' := by
  unfold Shape Kid at *
  rw [hth]
  have hz : ∀ k u, k ≤ u → (∀ u, k ≤ u → Y u = {}) → Y' u = {} := fun k u hu hy => by
    rw [hfr u (.inl (hy u hu))]; exact hy u hu
  obtain ⟨h0, ⟨hsz, hy0, hyu⟩ | ⟨hsz, h1, hk1, hyu⟩ | ⟨hsz, h1, h2, h3, hk1, hk2, hyu⟩⟩ := h
  · exact ⟨h0, .inl ⟨hsz, by rw [hfr 0 (.inr hy0)]; exact hy0, fun u hu => hz 1 u hu hyu⟩⟩
  · exact ⟨h0, .inr (.inl ⟨hsz, by rw [hph]; exact h1, by simp only [hph]; exact hk1,
      fun u hu => hz 2 u hu hyu⟩)⟩
  · exact ⟨h0, .inr (.inr ⟨hsz, by rw [hph]; exact h1, by rw [hph]; exact h2, by rw [hph]; exact h3,
      by simp only [hph]; exact hk1, by simp only [hph]; exact hk2, fun u hu => hz 3 u hu hyu⟩)⟩

/-- Only `main` (thread 0) is at a place of `main`. -/
theorem Shape.zero {Y : ThreadId → X} {m : Mem} (h : Shape Y m) {u : ThreadId}
    (hp : (Y u).ph.isMain = true) : u = 0 := by
  obtain ⟨-, ⟨-, -, hu⟩ | ⟨-, -, ⟨_, -, hk1, -⟩, hu⟩ |
    ⟨-, -, -, -, ⟨_, -, hk1, -⟩, ⟨_, -, hk2, -⟩, hu⟩⟩ := h
  · rcases u with _ | u
    · rfl
    · rw [hu (u + 1) (Nat.le_add_left 1 u)] at hp; exact absurd hp (by decide)
  · rcases u with _ | _ | u
    · rfl
    · revert hk1 hp; cases (Y 1).ph <;> decide
    · rw [hu (u + 2) (Nat.le_add_left 2 u)] at hp; exact absurd hp (by decide)
  · rcases u with _ | _ | _ | u
    · rfl
    · revert hk1 hp; cases (Y 1).ph <;> decide
    · revert hk2 hp; cases (Y 2).ph <;> decide
    · rw [hu (u + 3) (Nat.le_add_left 3 u)] at hp; exact absurd hp (by decide)

/-- Only the two waiters (threads 1 and 2) are at a waiter's place. -/
theorem Shape.kid {Y : ThreadId → X} {m : Mem} (h : Shape Y m) {u : ThreadId}
    (hp : (Y u).ph.isKid = true) : u = 1 ∨ u = 2 := by
  obtain ⟨-, ⟨-, h0, hu⟩ | ⟨-, h0, -, hu⟩ | ⟨-, h0, -, -, -, -, hu⟩⟩ := h
  · rcases u with _ | u
    · rw [h0] at hp; exact absurd hp (by decide)
    · rw [hu (u + 1) (Nat.le_add_left 1 u)] at hp; exact absurd hp (by decide)
  · rcases u with _ | _ | u
    · rw [h0] at hp; exact absurd hp (by decide)
    · exact .inl rfl
    · rw [hu (u + 2) (Nat.le_add_left 2 u)] at hp; exact absurd hp (by decide)
  · rcases u with _ | _ | _ | u
    · revert h0 hp; cases (Y 0).ph <;> decide
    · exact .inl rfl
    · exact .inr rfl
    · rw [hu (u + 3) (Nat.le_add_left 3 u)] at hp; exact absurd hp (by decide)

/-- A thread not at a waiter's end was not joined (`Kid`). -/
theorem Shape.unjoined {Y : ThreadId → X} {m : Mem} (h : Shape Y m) {u : ThreadId}
    (hu : (Y u).ph ≠ .fin) : joinedB m u = false := by
  have hk : ∀ v, Kid Y m v → v = u → joinedB m u = false := fun v ⟨j, hj, _, hf⟩ e => by
    subst e; unfold joinedB; rw [hj]
    cases j
    · simp
    · exact absurd (hf rfl) hu
  have hn : m.threads.size ≤ u → joinedB m u = false := fun hs => by
    unfold joinedB; rw [Array.getElem?_eq_none hs]; simp
  by_cases h0 : u = 0
  · subst h0; simp [joinedB]
  obtain ⟨-, ⟨hs, -⟩ | ⟨hs, -, hk1, -⟩ | ⟨hs, -, -, -, hk1, hk2, -⟩⟩ := h
  · exact hn (by unfold ThreadId at *; omega)
  · rcases (by unfold ThreadId at *; omega : u = 1 ∨ 2 ≤ u) with e | e
    · exact hk 1 hk1 e.symm
    · exact hn (by rw [hs]; exact e)
  · rcases (by unfold ThreadId at *; omega : u = 1 ∨ u = 2 ∨ 3 ≤ u) with e | e | e
    · exact hk 1 hk1 e.symm
    · exact hk 2 hk2 e.symm
    · exact hn (by rw [hs]; exact e)

/-- A thread at a waiting place of the condition is one of the two waiters (`xc`, `places`). -/
theorem U.kid_of_waits {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U Lo G rX m) {u : ThreadId}
    (hw : ((G u).2.c).waits = true) : u = 1 ∨ u = 2 := by
  rcases hu.xc u (fun hc => by rw [hc] at hw; cases hw) with h' | ⟨rfl, -⟩
  · exact hu.shape.kid (by rw [h']; rfl)
  · rw [hu.places] at hw; cases hw

/-- Only `main`, in its `broadcast`, is at a signaller's place (`FCond.Inv.sx`). -/
theorem U.sig0 {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U Lo G rX m) {u : ThreadId}
    (h : ((G u).2.c).sig = true) : u = 0 ∧ (G u).2.ph = .bc := by
  have h2 : (G u).2.ph = .bc := hu.cinv.sx u h
  exact ⟨hu.shape.zero (by rw [h2]; rfl), h2⟩

/-- At most the two waiters are registered. -/
theorem nreg_le {G : ThreadId → Gh} (h : ∀ u, ((G u).2.c).isReg = true → u = 1 ∨ u = 2)
    (T : Nat) : (C Lo).nreg G T ≤ 2 := by
  unfold FCond.nreg
  refine Nat.le_trans (tsum_le (h := fun u => if u ∈ [1, 2] then 1 else 0) fun u _ => ?_)
    (Nat.le_trans (tsum_mono _ (Nat.le_add_right T 3))
      (Nat.le_of_eq (tsum_mem (by decide) fun u hu => ?_)))
  · by_cases hr : ((G u).2.c).isReg = true
    · have hm : u ∈ [1, 2] := by rcases h u hr with rfl | rfl <;> decide
      simp only [hm, ↓reduceIte]; split <;> omega
    · have : ((C Lo).ph (G u)).isReg = false := Bool.eq_false_iff.mpr hr
      simp [this]
  · simp at hu; omega

/-! ## A step of the condition's code -/

theorem ne_SE : Lo.WS ≠ Lo.WE := fun h => by
  have h1 : Lo.so = Lo.so + 4 := congrArg Word.o h
  omega

theorem two_ap {W : Word 32 4} (h : Two Lo W) : W.ApartL (L Lo).toLockWord := by
  rcases h with rfl | rfl
  · exact apS Lo
  · exact apE Lo

/-- Two of the two words: the same, or apart (`FCond.MStep.word`). -/
theorem two_word {W W' : Word 32 4} (h : Two Lo W) (h' : Two Lo W') :
    W' = W ∨ W.b ≠ W'.b ∨ W.o + 4 ≤ W'.o ∨ W'.o + 4 ≤ W.o :=
  (two_apart h h').imp_right StructLo.apart_of

/-- An access at one of the two words is in the `Gate` past the mutex. -/
theorem two_fp {e : FootprintEntry} {W : Word 32 4} (hW : Two Lo W)
    (h : e.block = W.b ∧ e.off = W.o ∧ e.len = 4) : e.block = 0 ∧ Lo.so ≤ e.off := by
  rcases hW with rfl | rfl
  · exact ⟨h.1, by rw [h.2.1]; exact Nat.le_refl _⟩
  · exact ⟨h.1, by rw [h.2.1]; show Lo.so ≤ Lo.so + 4; omega⟩

/-- **A step of the condition's code keeps `U`** (`FLock.Fits.kstep` of `FCond.prim`). -/
theorem cstep (G : ThreadId → Gh) (rY : Res) (m m' : Mem) (t : ThreadId) (p : CPh) (q : LPh)
    (h : Res) (W : Word 32 4) (hW : W = (C Lo).S ∨ W = (C Lo).Ep)
    (hn : CPh.Next ((C Lo).ph (G t)) p)
    (hq : (q = (L Lo).ph (G t) ∧ h = (L Lo).held (G t)) ∨
      (((L Lo).ph (G t) = .out ∨ ((L Lo).ph (G t) = .away ∧ ((C Lo).ph (G t)).isReg = true)) ∧
        (q = .out ∨ (q = .away ∧ p.waits = true)) ∧ h = rnil))
    (hu : U Lo G (rsum (W.cellsR m) rY) m) (hY : ∀ l, W.In l → rY.heap l = none)
    (hs : (C Lo).MStep W t m m')
    (hEp : (C Lo).Ep.hist m' = (C Lo).Ep.hist m ∨
      ∃ q n h, (C Lo).ph (G t) = .inc q n h ∧ p = .wk n q h)
    (hsg : (C Lo).SigStep t ((C Lo).ph (G t)) p m m')
    (hI : (C Lo).Inv (L Lo) (upd G t ((L Lo).set ((C Lo).set (G t) p) q h)) m')
    (hlv : (G t).2.c = .out → joinedB m t = false) :
    U Lo (upd G t ((L Lo).set ((C Lo).set (G t) p) q h)) (rsum (W.cellsR m') rY) m' := by
  have hW2 : Two Lo W := hW
  -- the stepping thread was not joined: out of the condition's code by `hlv`, inside it a waiter
  -- in its loop (not at its end) or `main`
  have hjt : joinedB m t = false := by
    by_cases hc : (G t).2.c = .out
    · exact hlv hc
    · rcases hu.xc t hc with h' | ⟨rfl, -⟩
      · exact hu.shape.unjoined (by show (G t).2.ph ≠ .fin; rw [h']; decide)
      · simp [joinedB]
  -- what the step does to the memory (`FCond.MStep.*`)
  have hth := hs.threads
  have hclk := hs.clocks
  have hfp : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨ (e.block = 0 ∧ Lo.so ≤ e.off) := fun _ he =>
    (hs.fp he).imp_right fun h => h.elim (two_fp hW2) (two_fp (.inr rfl))
  have hbef : ∀ c, (L Lo).Before m c → (L Lo).Before m' c := fun _ ⟨i, l, hl, hc⟩ =>
    ⟨i, l, hs.lockLoc (two_ap hW2) (apE Lo) hl, hc⟩
  have hkE : Lo.WE.key m' = Lo.WE.key m := hs.key hu.we
  have hkL : (L Lo).key m' = (L Lo).key m :=
    let ⟨_, hb₀, _⟩ := hu.blk; (L Lo).key_of_addrs hs.addrs hb₀
  have hwd := fun W' (hW' : Two Lo W') (h : W'.Ok m) =>
    hs.word h (two_word hW2 hW') (two_word (W := Lo.WE) (.inr rfl) hW')
  have hn' : CPh.Next ((G t).2.c) p := hn
  -- the new ghost values
  obtain ⟨G', hG'⟩ : ∃ G', G' = upd G t ((L Lo).set ((C Lo).set (G t) p) q h) := ⟨_, rfl⟩
  rw [← hG'] at hI ⊢
  have hG : ∀ u, u ≠ t → G' u = G u := fun u hu => by rw [hG']; exact upd_ne _ _ hu
  have hXt : (G' t).2 = { (G t).2 with c := p } := by rw [hG', upd_self]; rfl
  have hct : (G' t).2.c = p := by rw [hXt]
  have hLt : (G' t).1.ph = q := by rw [hG', upd_self]; rfl
  have hph : ∀ u, (G' u).2.ph = (G u).2.ph ∧ (G' u).2.sz = (G u).2.sz ∧
      (G' u).2.jd = (G u).2.jd := fun u => by
    by_cases e : u = t
    · subst e; rw [hXt]; exact ⟨rfl, rfl, rfl⟩
    · rw [hG u e]; exact ⟨rfl, rfl, rfl⟩
  have hjB : ∀ u, joinedB m' u = joinedB m u := fun u => by unfold joinedB; rw [hth]
  have hcw : ∀ u, ((G' u).2.c).waits = true → ((G u).2.c).waits = true := fun u hw => by
    by_cases e : u = t
    · subst e; rw [hct] at hw; exact CPh.Next.waits hn hw
    · rwa [hG u e] at hw
  have hcc : ∀ u, ((G' u).2.c).crit = true → ((G u).2.c).crit = true := fun u hw => by
    by_cases e : u = t
    · subst e; rw [hct] at hw; exact CPh.Next.crit hn hw
    · rwa [hG u e] at hw
  have hinc : p.sig = true → (G t).2.ph = .bc := fun hp => by
    have h2 : (G' t).2.ph = .bc := hI.sx t (by show ((G' t).2.c).sig = true; rw [hct]; exact hp)
    rw [(hph t).1] at h2; exact h2
  -- a holder keeps the mutex in the step (only a thread out of it or asleep moves)
  have hkeep : ∀ u, (G u).1.ph = .holds → (G' u).1.ph = .holds := fun u hh => by
    by_cases e : u = t
    · rw [e] at hh ⊢
      rw [hLt]
      rcases hq with ⟨rfl, -⟩ | ⟨h1, -, -⟩
      · exact hh
      · rcases h1 with h1 | ⟨h1, -⟩ <;>
          rw [show (L Lo).ph (G t) = (G t).1.ph from rfl, hh] at h1 <;> cases h1
    · rw [hG u e]; exact hh
  have hcrH : ((G t).2.c).crit = true → (G' t).1.ph = .holds := fun hc =>
    hkeep t (hu.cinv.crit t hc)
  -- the state's writes: the same, or the stepping thread's new write
  have hpos : 0 < ((C Lo).S.hist m).size := hu.cinv.spos
  have hSh : (C Lo).S.hist m' = (C Lo).S.hist m ∨
      ∃ x : Word.Entry, x.clock = m'.clocks[t]! ∧
        (C Lo).S.hist m' = ((C Lo).S.hist m).push x := by
    rcases (hs.word_rmw hu.ws (two_word hW2 (.inl rfl))
      (two_word (W := Lo.WE) (.inr rfl) (.inl rfl))).2 with e | ⟨-, ord, v, e⟩
    · exact .inl e
    · exact .inr ⟨_, rfl, e⟩
  -- `waiters` rises only at a registration: the stepping thread leaves the critical code
  have hnew : ∀ x, (C Lo).S.hist m' = ((C Lo).S.hist m).push x →
      FCond.wOf ((C Lo).lastS m) < FCond.wOf x → ((G t).2.c).crit = true := fun x e hlt => by
    refine Classical.byContradiction fun hcr => ?_
    have hno : ∀ u, ((C Lo).ph (G' u)).isReg = true → ((C Lo).ph (G u)).isReg = true :=
      fun u hr => by
        by_cases e' : u = t
        · subst e'
          cases h2 : ((C Lo).ph (G u)).isReg
          · have hp : p.isReg = true := by rw [← hct]; exact hr
            exact absurd (hn'.crit_of_reg hp h2) hcr
          · rfl
        · rwa [hG u e'] at hr
    obtain ⟨T, hT, hw, -⟩ := hu.cinv.cnt
    obtain ⟨T', hT', hw', -⟩ := hI.cnt
    have hle : (C Lo).nreg G' (T + T') ≤ (C Lo).nreg G (T + T') :=
      tsum_le fun u _ => by
        by_cases hr : ((C Lo).ph (G' u)).isReg = true
        · simp [hr, hno u hr]
        · simp [hr]
    rw [FCond.nreg_ext hT' (Nat.le_add_left T' T), FCond.nreg_ext hT (Nat.le_add_right T T')]
      at hle
    rw [FCond.lastS_push e] at hw'
    omega
  have hwle : (G 0).2.ph.preLock = false → ∀ x,
      (C Lo).S.hist m' = ((C Lo).S.hist m).push x → FCond.wOf x ≤ FCond.wOf ((C Lo).lastS m) :=
    fun hl x e => Nat.le_of_not_lt fun hlt => by
      rw [hu.ent t (hnew x e hlt)] at hl; cases hl
  have hSW : (G 0).2.ph.preLock = false → (C Lo).Sated m → (C Lo).Sated m' := fun hl hsw => by
    rcases hSh with e | ⟨x, -, e⟩
    · exact (FCond.Sated.congr e).mpr hsw
    · exact hI.sated_push hpos e hsw (hwle hl x e)
  -- the epoch's writes: the same, or the `epoch += 1` of `main` at `inc`; not both words move
  have hEp' : Lo.WE.hist m' = Lo.WE.hist m ∨
      ∃ q n h', (G t).2.c = .inc q n h' ∧ p = .wk n q h' := hEp
  have hEh : Lo.WE.hist m' = Lo.WE.hist m ∨ ∃ x, Lo.WE.hist m' = (Lo.WE.hist m).push x :=
    ((hwd _ (.inr rfl) hu.we).2).imp_right fun ⟨_, x, e⟩ => ⟨x, e⟩
  have hSE : Lo.WS.hist m' = Lo.WS.hist m ∨ Lo.WE.hist m' = Lo.WE.hist m := by
    rcases (hwd _ (.inl rfl) hu.ws).2 with e | ⟨e, -⟩
    · exact .inl e
    · rcases (hwd _ (.inr rfl) hu.we).2 with e' | ⟨e', -⟩
      · exact .inr e'
      · exact absurd (e.trans e'.symm) ne_SE
  -- a new waiter in the futex queue is `t` at the epoch
  have hwt : ∀ w ∈ m'.waiters, w ∈ m.waiters ∨ w = (t, Lo.WE.key m) := fun _ hw => hs.waiters hw
  refine ⟨?_, fun e he hr => ?_, StructLo.Rest.step (two_cw hW2) hu.rest rfl hY
      fun l _ hw => hs.cells hw,
    hu.blk.of_block fun _ _ hb => hs.block hb, (hwd _ (.inl rfl) hu.ws).1,
    (hwd _ (.inr rfl) hu.we).1, hI, ?_, fun h0 => ?_, fun h1 => ?_, ?_, fun u h0 => ?_,
    fun h0 j hj hr => ?_, fun n hn => ?_, fun h1 => ?_, fun w hw => ?_, fun u hu' => ?_,
    fun u => by rw [hjB, (hph 0).2.2]; exact hu.jn u,
    fun u hj => hu.jc_step hjt (fun _ e => hs.others e) (hclk 0) u (by rw [← hjB]; exact hj)⟩
  · -- shape
    refine Shape.congr hu.shape hth (fun u => (hph u).1) fun u hfr => ?_
    by_cases e : u = t
    · subst e
      have hc : (G u).2.c = .out := by rcases hfr with h' | h' <;> rw [h']
      have hp : p = .out := by
        rcases CPh.Next.of_out (hc ▸ hn') with h' | h'
        · exact h'
        · have := hinc h'
          rcases hfr with h'' | h'' <;> rw [h''] at this <;> cases this
      show (G' u).2 = (G u).2
      rw [hXt, hp, ← hc]
    · show (G' u).2 = (G u).2
      rw [hG u e]
  · -- io
    rcases hfp e he with h' | ⟨hb, ho⟩
    · rcases hu.io e h' hr with ⟨hk, h''⟩ | h''
      · exact .inl ⟨hk, Conc.someLe_mono hth (fun u _ => hclk u) h''⟩
      · exact .inr (Conc.allLe_mono hth (fun u _ => hclk u) h'')
    · have h3 : e.off < Lo.io := hr.2.2
      have := Lo.ok; omega
  · -- places
    cases hw : ((G' 0).2.c).waits
    · rfl
    · have := hcw 0 hw; rw [hu.places] at this; cases this
  · -- hold
    rw [(hph 0).1] at h0
    exact hkeep 0 (hu.hold h0)
  · -- ep1
    rw [(hph 0).1] at h1
    rcases hEp' with e | ⟨_, _, _, e, -⟩
    · rw [e]; exact hu.ep1 h1
    · obtain ⟨rfl, h3⟩ := hu.sig0 (u := t) (by rw [e]; rfl)
      rw [h3] at h1; cases h1
  · -- epB: only a registration raises the sum, and it is before the broadcast
    have hb := hu.epB
    have hI1 : ∀ c : CPh, (if c.incQ.isSome then 1 else 0) ≤ 1 := fun c => by split <;> omega
    have hi0 := hI1 ((G 0).2.c)
    have hi0' := hI1 ((G' 0).2.c)
    have hsv0 := (hu.cinv.sv _ (by omega : ((C Lo).S.hist m).size - 1 < _)).2
    -- `main`'s pending count rises only at its post, which raises `signals`
    have hpend : (if ((G' 0).2.c).incQ.isSome then 1 else 0) ≤
        (if ((G 0).2.c).incQ.isSome then 1 else 0) ∨
        (((C Lo).S.hist m').size = ((C Lo).S.hist m).size + 1 ∧
          FCond.sOf ((C Lo).lastS m) < FCond.sOf ((C Lo).lastS m')) := by
      by_cases e : t = 0
      · subst e
        by_cases hpi : p.incQ.isSome = true
        · obtain ⟨q₀, n₀, h₀, rfl⟩ : ∃ q₀ n₀ h₀, p = .inc q₀ n₀ h₀ := by
            cases p with
            | inc q₀ n₀ h₀ => exact ⟨q₀, n₀, h₀, rfl⟩
            | _ => simp [CPh.incQ] at hpi
          rcases hn'.to_inc with ⟨sh, c, hc⟩ | hc
          · obtain ⟨hq', ⟨x, hx⟩, -, -, hlt⟩ := FCond.SigStep.inc_fresh (C := C Lo) (L := L Lo)
              (G := G) (G' := G') hc hct hG
              (by show (C Lo).SigStep 0 ((C Lo).ph (G 0)) (G' 0).2.c m m'; rw [hct]; exact hsg)
              hu.cinv hI
            refine .inr ⟨by rw [hx, Array.size_push], ?_⟩
            rw [FCond.lastS_push hx]
            rw [hx, hq', Word.get_push_eq, Word.get_push_lt (by omega)] at hlt
            exact hlt
          · exact .inl (Nat.le_of_eq (by rw [hct, hc]))
        · exact .inl (by rw [hct]; simp [hpi])
      · exact .inl (Nat.le_of_eq (by rw [hG 0 (Ne.symm e)]))
    rcases hSh with e | ⟨x, -, e⟩
    · -- the state stays
      rw [FCond.lastS_congr e]
      rcases hEh with e' | ⟨y, e'⟩
      · rw [e']
        rcases hpend with h' | ⟨hsz, -⟩
        · omega
        · rw [e] at hsz; omega
      · -- `epoch += 1`: `main` from `inc` to `wk`
        obtain ⟨q₀, n₀, h₀, hc, hp⟩ := hEp'.resolve_left fun e'' => by
          rw [e''] at e'; have := congrArg Array.size e'; simp at this
        obtain ⟨rfl, -⟩ := hu.sig0 (u := t) (by rw [hc]; rfl)
        rw [hct, hp, e', Array.size_push]
        rw [hc] at hb
        simp only [CPh.incQ, Option.isSome_some, Option.isSome_none, Bool.false_eq_true,
          ↓reduceIte] at hb ⊢
        omega
    · -- a new state write: the epoch stays (`hSE`)
      have hE : Lo.WE.hist m' = Lo.WE.hist m := hSE.resolve_left fun e' => by
        have e2 : (C Lo).S.hist m = ((C Lo).S.hist m).push x := e'.symm.trans e
        have := congrArg Array.size e2; simp at this
      have hst := hI.step_push hpos e
      have hsv := (hI.sv ((C Lo).S.hist m).size (by rw [e, Array.size_push]; omega)).2
      rw [e, Word.get_push_eq] at hsv
      have hpend' : (if ((G' 0).2.c).incQ.isSome then 1 else 0) ≤
          (if ((G 0).2.c).incQ.isSome then 1 else 0) ∨
          FCond.sOf ((C Lo).lastS m) < FCond.sOf x := by
        rw [FCond.lastS_push e] at hpend; exact hpend.imp_right And.right
      rw [hE, FCond.lastS_push e]
      unfold FCond.SStep at hst
      by_cases hlt : FCond.wOf ((C Lo).lastS m) < FCond.wOf x
      · -- a registration: before the broadcast, with the epoch's one write and two waiters
        have hl := hu.ent t (hnew x e hlt)
        have hbc : (G 0).2.ph.bcd = false := by
          revert hl; cases (G 0).2.ph <;> decide
        have h1 := hu.ep1 hbc
        have hc00 : (G 0).2.c = .out := Classical.byContradiction fun hc => by
          rcases hu.xc 0 hc with h' | ⟨-, h'⟩ <;> rw [h'] at hl <;> cases hl
        have hc0 : (G' 0).2.c = .out := by
          by_cases e' : t = 0
          · subst e'
            rcases CPh.Next.of_out (hc00 ▸ hn') with h' | h'
            · rw [hct, h']
            · have := hinc h'; rw [this] at hl; cases hl
          · rw [hG 0 (Ne.symm e')]; exact hc00
        have hw2 : FCond.wOf x ≤ 2 := by
          obtain ⟨T', hT', hw', -⟩ := hI.cnt
          rw [FCond.lastS_push e] at hw'
          rw [hw']
          exact nreg_le (Lo := Lo) (fun u hr => hu.kid_of_waits (hcw u (CPh.isReg_waits hr))) T'
        rw [h1, hc0]
        simp only [CPh.incQ, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
        omega
      · rcases hpend' with h' | h' <;> omega
  · -- ent
    rw [(hph 0).1]; exact hu.ent u (hcc u h0)
  · -- reg: a registration in this step is by the holder `t`
    rw [(hph 0).1] at h0 ⊢
    have hold : ∀ j < ((C Lo).S.hist m).size,
        (j = 0 ∨ FCond.wOf ((C Lo).S.hist m)[j - 1]! < FCond.wOf ((C Lo).S.hist m)[j]!) →
        VClock.le ((C Lo).S.hist m)[j]!.clock (m'.clocks[0]!) = true ∨
        ((G 0).2.ph.preLock ∧ ((∃ u, (G' u).1.ph = .holds ∧
            VClock.le ((C Lo).S.hist m)[j]!.clock (m'.clocks[u]!) = true) ∨
          (L Lo).Before m' ((C Lo).S.hist m)[j]!.clock)) := fun j hj hr => by
      rcases hu.reg h0 j hj hr with h' | ⟨hlk, h' | h'⟩
      · exact .inl (VClock.le_trans h' (hclk 0))
      · obtain ⟨u, hh, hle⟩ := h'
        exact .inr ⟨hlk, .inl ⟨u, hkeep u hh, VClock.le_trans hle (hclk u)⟩⟩
      · exact .inr ⟨hlk, .inr (hbef _ h')⟩
    rcases hSh with e | ⟨x, hx, e⟩
    · rw [e] at hj hr ⊢; exact hold j hj hr
    · rw [e, Array.size_push] at hj
      by_cases hj' : j < ((C Lo).S.hist m).size
      · rw [e, Word.get_push_lt hj'] at hr ⊢
        rw [Word.get_push_lt (by omega : j - 1 < _)] at hr
        exact hold j hj' hr
      · obtain rfl : j = ((C Lo).S.hist m).size := by omega
        rw [e, Word.get_push_eq, Word.get_push_lt (by omega)] at hr
        rw [e, Word.get_push_eq, hx]
        have hlt : FCond.wOf ((C Lo).lastS m) < FCond.wOf x := by
          rcases hr with hr | hr
          · omega
          · exact hr
        have hc := hnew x e hlt
        exact .inr ⟨hu.ent t hc, .inl ⟨t, hcrH hc, VClock.le_refl _⟩⟩
  · -- snap: no registration while `main` is in its `broadcast`
    rw [(hph 0).2.1] at hn
    obtain ⟨hbc, hn0, hle⟩ := hu.snap n hn
    have hl : (G 0).2.ph.preLock = false := by rw [hbc]; rfl
    refine ⟨by rw [(hph 0).1]; exact hbc, hn0, fun p hp1 hp2 => ?_⟩
    rcases hSh with e | ⟨x, -, e⟩
    · rw [e] at hp2 ⊢; exact hle p hp1 hp2
    · rw [e, Array.size_push] at hp2
      by_cases hp3 : p + 1 < ((C Lo).S.hist m).size
      · rw [e, Word.get_push_lt hp3, Word.get_push_lt (by omega)]; exact hle p hp1 hp3
      · obtain rfl : p = ((C Lo).S.hist m).size - 1 := by omega
        rw [show ((C Lo).S.hist m).size - 1 + 1 = ((C Lo).S.hist m).size by omega, e,
          Word.get_push_eq, Word.get_push_lt (by omega)]
        exact hwle hl x e
  · -- sat: after the broadcast, `signals = waiters` stays
    rw [(hph 0).1] at h1
    exact hSW (by rw [h1]; rfl) (hu.sat h1)
  · -- q
    rw [hkL, hkE]
    rcases hwt w hw with h' | rfl
    · exact hu.q w h'
    · exact .inr rfl
  · -- xc
    by_cases e : u = t
    · subst e
      have hp' : p ≠ .out := by rw [hct] at hu'; exact hu'
      rw [(hph u).1]
      by_cases hc : (G u).2.c = .out
      · rcases CPh.Next.of_out (hc ▸ hn') with h' | h'
        · exact absurd h' hp'
        · exact .inr ⟨hu.shape.zero (by rw [hinc h']; rfl), hinc h'⟩
      · exact hu.xc u hc
    · rw [hG u e] at hu' ⊢; exact hu.xc u hu'

/-! ## The protocol has the lock -/

variable {kidOf : Tgt → Option Ptr}

/-- A same-memory change of the caller's part leaves `U` unchanged. -/
theorem U_part {G : ThreadId → Gh} {rX : Res} {m : Mem} {t : ThreadId} {r : Res}
    (hu : U Lo G rX m) (hi : (L Lo).Inv G rX m)
    (hi' : (L Lo).Inv (upd G t ((L Lo).setPart (G t) r)) rX m) :
    U Lo (upd G t ((L Lo).setPart (G t) r)) rX m := by
  obtain ⟨rY, hrX, hY⟩ := StructLo.Rest.split (fun _ => Lo.ws_cw) hu.rest
  subst rX
  exact U_own_native (.inl rfl) hu hi hY (FStepIn.refl _ _) (fun _ _ => rfl) hi' rfl rfl hu.jc

/-- A tick keeps `U` (a native framed step on the thread's own part). -/
theorem tickStable (t : ThreadId) (G : ThreadId → Gh) (rX : Res) (m : Mem)
    (G' : ThreadId → Gh) (rX' : Res) (m' : Mem)
    (hs : (L Lo).PartTick t G rX m G' rX' m') (hu : U Lo G rX m) : U Lo G' rX' m' := by
  obtain ⟨hc, hlv, hi, r, _, rfl, rfl, rfl, hi'⟩ := hs
  obtain ⟨rY, hrX, hY⟩ := StructLo.Rest.split (fun _ => Lo.ws_cw) hu.rest
  subst hrX
  have hst : FStepIn (rsum ((L Lo).wordR m) (rsum (Lo.WS.cellsR m) rY)).heap.erase m _ :=
    FStepIn.ticked _ _
  exact U_own_native (.inl rfl) hu hi hY hst (fun _ _ => rfl) hi' rfl rfl
    (hu.jc_fstep hst (by rw [hc]; exact (hi.ht_or hlv).2))

/-- **The protocol has the lock**, for the threads that run its code (`ok`). -/
theorem fitsL : (L Lo).Fits (FPrim.empty Gh) (proto Lo kidOf) (U Lo) ok :=
  .ofLock (fun _ _ => Iff.rfl) (fun _ h => h.1) (fun _ h => h.1) (fun _ _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) stable (fun _ _ _ t _ hu => atStop t hu) tickStable
    fun _ _ _ _ _ _ => FLock.NoGather.of_R _ fun _ => .sep (.up _) (.up _)

/-- `R` reads the program places only. -/
theorem R_congr {Y Y' : ThreadId → X} (h : ∀ u, (Y' u).ph = (Y u).ph) : R Lo Y' = R Lo Y := by
  unfold R nOf; rw [h 0, h 1, h 2]

/-- **The protocol has the condition** (the lock's laws as for `fitsL`); the window: the epoch
has at most five writes (`epB`). -/
theorem fitsC : (C Lo).Fits (L Lo) (proto Lo kidOf) (U Lo) ok where
  win _ _ m hu _ _ _ _ _ _ _ := by
    have h5 : (Lo.WE.hist m).size ≤ 5 := by have := hu.epB; omega
    show (Lo.WE.hist m).size ≤ _
    omega
  toFits := { fitsL with
  kfin g h := by show g.2.c = _; rw [h.2.1]
  kjoins g h := h.2.2
  sub _ _ _ hu := ⟨hu.cinv, fun W hW => by
    rcases hW with rfl | rfl
    · exact ⟨hu.ws, StructLo.Rest.split (S := Lo.st) (fun _ => Lo.ws_cw) hu.rest⟩
    · exact ⟨hu.we, StructLo.Rest.split (S := Lo.st) (fun _ => Lo.we_cw) hu.rest⟩⟩
  apart W hW := by rcases hW with rfl | rfl <;> first | exact apS Lo | exact apE Lo
  lph _ _ := rfl
  lpart _ _ := rfl
  lheld _ _ := rfl
  lR G t p r hr := by
    change R Lo (fun u => (upd G t ((C Lo).set (G t) p) u).2) r
    rw [R_congr (Y := fun u => (G u).2) fun u => by
      show (upd G t ((C Lo).set (G t) p) u).2.ph = (G u).2.ph
      by_cases e : u = t
      · subst e; rw [upd_self]; rfl
      · rw [upd_ne _ _ e]]
    exact hr
  ph_l _ _ _ := rfl
  set_l _ _ _ _ := rfl
  ph_part _ _ := rfl
  set_part _ _ _ := rfl
  role_l _ _ _ _ := Iff.rfl
  role_part _ _ _ := Iff.rfl
  ok_calm _ _ _ hp hq := ⟨fun h => ⟨hq, h.2⟩, fun h => ⟨hp, h.2⟩⟩
  kstep := by
    intro t G rX m G' rX' m' hs hu
    rcases hs with hs | hs
    · have hlv := FCond.prim_step_unjoined hs
      rcases hs with ⟨W, rY, hW, rfl, rfl, hY, hI,
      ⟨p, q, h, ⟨hn, hq, hs, hEp, hsg, -⟩, -, rfl⟩ | ⟨r, hat, hi, hc, hs, hcW, -, -, hL, rfl⟩⟩
      · exact cstep G rY m m' t p q h W hW hn hq hu hY hs hEp hsg hI fun h => (hlv h).2
      · exact U_own_native hW hu hi hY hs.cells hcW hL rfl rfl (hu.jc_fstep hs.cells
          (by rw [hc]; exact (hi.ht (by rcases hat with h | h <;> rw [h] <;> decide)).2))
    · exact tickStable t G rX m G' rX' m' hs hu }

/-- The `Gate`'s layout with an `Io`: `io` at 0, the mutex at 16, the condition's state and epoch
at 20 and 24, `n` at 28, `open` at 32. -/
def ioLo : Layout where
  size := 40
  align := 8
  io := 16
  mo := 16
  so := 20
  no := 28
  oo := 32
  c := 2
  c_ok := by decide
  ok := by decide
  fits := by decide

end Gate
end Zig
