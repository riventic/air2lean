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
  - `hroom`: at most the two waiters are registered.
  - the window (`Fits.win`): the epoch has its first write until `main`'s broadcast (`ep1`) and
    moves at most once (`ep2`, `epS`, `incE`): only `main` posts, once.
  - the broadcast's post (`FCond.SigPost.sated`): every state write happened before `main` by
    its call (`reg`: a registration is made holding the mutex, before `main`'s lock), and no
    registration follows the call snapshot (`snap`), so at the return `signals = waiters`
    (`sat`), which the waiters' consumes keep. Before the broadcast no signal exists (`s0`), so
    no waiter consumes.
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
number of the state's writes at the call. -/
structure X where
  ph : Ph := .none
  c : CPh := .out
  sz : Option Nat := none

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

/-- The threads that run the lock's code: out of the condition's busy code (`CPh.busy`). -/
def ok (g : Gh) : Prop := (g.2.c).busy = false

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
  /-- Until `main` broadcasts, the epoch has its first write and no signal was posted. -/
  ep1 : (G 0).2.ph.bcd = false → (Lo.WE.hist m).size = 1
  s0 : (G 0).2.ph.bcd = false → FCond.sOf ((C Lo).lastS m) = 0
  /-- The epoch moves at most once: `main`'s one `epoch += 1`, after its post, which leaves no
  room for another post (`incE`, `epS`). This gives the window (`Fits.win`). -/
  ep2 : (Lo.WE.hist m).size ≤ 2
  epS : (Lo.WE.hist m).size = 2 → (C Lo).Sated m
  incE : ∀ q n h, (G 0).2.c = .inc q n h → (Lo.WE.hist m).size = 1 ∧ (C Lo).Sated m
  /-- A thread in the condition's critical code: `main` is before its lock in `gateOpen`. -/
  ent : ∀ u, ((G u).2.c).crit → (G 0).2.ph.preLock
  /-- Until `main`'s `broadcast`, every state write happened before `main`, or `main` is before
  its lock and the write happened before the mutex's holder or its release. -/
  reg : (G 0).2.ph.bcd = false → ∀ j < ((C Lo).S.hist m).size,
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

variable {Tgt : Type}

/-- The protocol, in strict mode; `kidOf` reads a waiter's argument from a spawn target. -/
def proto (kidOf : Tgt → Option Ptr) : Proto Tgt Gh where
  inv G m := ∃ rX, (L Lo).Inv G rX m ∧ U Lo G rX m
  init tgt g := kidOf tgt = some sPtr ∧ ∃ rp, plain rp ∧ g = (⟨.out, rp, rnil⟩, { ph := .lk })
  fin g := g.1.ph = .gone ∧ g.2 = { ph := .fin }
  strict := true
  joins g := g.1.ph = .out ∧ g.2 = { ph := .jn }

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
    (reg : (G 0).2.ph.bcd = false → ∀ j < ((C Lo).S.hist m).size,
      VClock.le ((C Lo).S.hist m)[j]!.clock (m'.clocks[0]!) = true ∨
      ((G 0).2.ph.preLock ∧ ((∃ u, (G' u).1.ph = .holds ∧
          VClock.le ((C Lo).S.hist m)[j]!.clock (m'.clocks[u]!) = true) ∨
        (L Lo).Before m' ((C Lo).S.hist m)[j]!.clock)))
    (q : ∀ w ∈ m'.waiters, w.2 = (L Lo).key m' ∨ w.2 = Lo.WE.key m') :
    U Lo G' rX' m' := by
  have hS : (C Lo).S.hist m' = (C Lo).S.hist m := hhS
  have hL : (C Lo).lastS m' = (C Lo).lastS m := FCond.lastS_congr hS
  refine ⟨shape, io, rest, blk, ws, we, cinv, by rw [hX 0]; exact hu.places,
    fun h => by rw [hX 0] at h; rw [hhE]; exact hu.ep1 h,
    fun h => by rw [hX 0] at h; rw [hL]; exact hu.s0 h, by rw [hhE]; exact hu.ep2,
    fun h => (FCond.Sated.congr hS).mpr (hu.epS (by rw [← hhE]; exact h)),
    fun q' n h hq => by
      rw [hX 0] at hq; rw [hhE]
      exact ⟨(hu.incE q' n h hq).1, (FCond.Sated.congr hS).mpr (hu.incE q' n h hq).2⟩,
    fun u h => by rw [hX u] at h; rw [hX 0]; exact hu.ent u h,
    fun h => by rw [hX 0] at h ⊢; rw [hS]; exact reg h,
    fun n h => by
      rw [hX 0] at h ⊢; rw [hS]; exact hu.snap n h,
    fun h => by rw [hX 0] at h; exact (FCond.Sated.congr hS).mpr (hu.sat h), q,
    fun u h => by rw [hX u] at h ⊢; exact hu.xc u h⟩

/-- **A step of the lock's code keeps `U`** (`FLock.Fits.stable`). -/
theorem stable (G : ThreadId → Gh) (rX : Res) (m m' : Mem) (t : ThreadId) (p : LPh) (h : Res)
    (hok : ok (G t)) (hn : ((L Lo).ph (G t)).next p = true) (_ : (L Lo).Inv G rX m)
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
    hwS hwE (hu.cinv.lstep hu.ws hu.we (apS Lo) (apE Lo) (weKey_ne Lo m) hok hna (fun _ _ _ => rfl) hs)
    (fun h0 j hj => ?_) (fun w hw => ?_)
  · have : (fun u => (upd G t ((L Lo).set (G t) p h) u).2) = fun u => (G u).2 := funext hX
    rw [this]; unfold Shape Kid at *; rw [hs.threads]; exact hu.shape
  · rcases hs.fp e he with h' | ⟨-, ho', -⟩
    · rcases hu.io e h' hr with ⟨hk, h''⟩ | h''
      · exact .inl ⟨hk, hs.someLe h''⟩
      · exact .inr (hs.allLe h'')
    · exact absurd hr (io_notL Lo ho')
  · rcases hu.reg h0 j hj with h' | ⟨hlk, h'⟩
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
    hu.places, hu.ep1, hu.s0, hu.ep2, hu.epS, hu.incE, hu.ent, hu.reg, hu.snap, hu.sat, hu.q,
    hu.xc⟩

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
