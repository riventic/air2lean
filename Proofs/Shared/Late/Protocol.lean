import Proofs.Shared.Handoff.Layout
import ZigLean.Sep.Sync.CondWindow
import ZigLean.Sep.Sync.Mutex
import ZigLean.Sep.Thread.ThreadFacts
import ZigLean.Conc.Share

/-!
# The second phase of `late`: a condition that starts after a join, once for every version

`late` (`tests/roadmap/cond-late/cond_late.zig`): `main` spawns a helper and joins it, and only then
stores the `Box` with the mutex, the condition and an event. It spawns a bystander, which waits on the
event and uses neither the mutex nor the condition, and a producer; `main` and the producer use the
condition (`main` waits until `ready`, the producer adds 4 to `v` under the mutex and signals); at the
end `main` sets the event and joins both. This file is the protocol of the program from `main`'s stores
into the `Box` on, for every layout (`Handoff.Layout`) and every implementation of the three sync
objects (`MutexImpl`, `CondImpl`, `EventImpl`). The part before it has another protocol
(`ForkJoin.first`), and `phased` puts the two one after the other (`Proofs/Shared/Late/Code.lean`).

- **The threads** (`Shape`): `main` 0, the helper 1, the bystander 2, the producer 3. The helper is
  joined and `gone` at every state (`U.g1`): the lock, the condition and the event start in a memory
  with a thread that has ended, which saw none of the `Box`'s stores. So the condition's and the event's
  words are `Ok` for the other threads only (`Alive`).
- **Ghost values** (`Gh = FLG × X`): the lock's part (`FLG`), and `X`: the thread's place in the
  program (`Ph`), its place in the condition's code (`CPh`) and in the event's (`EPh`). `main` is at
  `run` from its last spawn to its unlock.
- **The lock** (`L`, `FLock.prod`): the mutex owns `v` and `ready`, whose values follow from the
  producer's place (`vOf`, `Ph.hasR`).
- **The condition** (`C`) and **the event** (`E`): only the producer in its `signal` signals
  (`FCond.sx`); only the bystander waits at the event (`FEvent.wx`), and only `main` sets it.
- **The rest `U`** has what the contracts need, as the hand-off's (`Proofs/Shared/Handoff/Protocol.lean`):
  the epoch's window (`ep1`, `ep2`, `epS`, `incE`), the entry of `main`'s wait (`ent`), its registration
  (`reg`, `w1`, `snap`), and `lvc`: after the producer's end a registered `main` is signalled. After
  `main`'s `set` the event is set (`est`).
- **No deadlock** (`Proofs/Shared/Late/Steps.lean`): the bystander may sleep at the event while `main`
  sleeps at the condition; the two arguments need each other's places, so one protocol has both.
-/

namespace Zig
namespace Late

open Zig.Handoff (Layout)
open Conc Conc.Proto Zig Zig.FAssn

/-- Where a thread is in the program (module doc). -/
inductive Ph where
  | none
  /-- The helper: joined. -/
  | jnd
  /-- `main` after its stores into the `Box`, before its spawn of the bystander. -/
  | pre
  /-- `main` before its spawn of the producer. -/
  | one
  /-- `main` from its last spawn to its unlock (the condition's loop). -/
  | run
  /-- `main` in the event's `set`. -/
  | st
  /-- `main` before its join of the bystander. -/
  | jn
  /-- `main` waits for the bystander: its join call consumed the handle. -/
  | jw
  /-- `main` before its join of the producer. -/
  | j2
  /-- `main` waits for the producer. -/
  | j3
  /-- The bystander before or in the event's `wait`. -/
  | bw
  /-- The bystander at its end. -/
  | bf
  /-- The producer before (or in) its lock. -/
  | lk
  /-- The producer holds the mutex. -/
  | hl
  /-- The producer stored `v = 7`. -/
  | v7
  /-- The producer stored `ready = true` (until it signals). -/
  | rdy
  /-- The producer in `signal`. -/
  | sg
  /-- The producer at its end. -/
  | fin
  deriving DecidableEq

namespace Ph

/-- `main`'s places after its spawns. -/
def isRun : Ph → Bool
  | .run | .st | .jn | .jw | .j2 | .j3 => true
  | _ => false

/-- The bystander's places. -/
def isBy : Ph → Bool
  | .bw | .bf => true
  | _ => false

/-- The producer's places. -/
def isProd : Ph → Bool
  | .lk | .hl | .v7 | .rdy | .sg | .fin => true
  | _ => false

/-- `main` in or after the event's `set`. -/
def setr : Ph → Bool
  | .st | .jn | .jw | .j2 | .j3 => true
  | _ => false

/-- `main` after the event's `set`. -/
def after : Ph → Bool
  | .jn | .jw | .j2 | .j3 => true
  | _ => false

/-- The bystander's record at `main`'s place: `main`'s join call consumes the handle. -/
def recB : Ph → ThreadRec
  | .jw => { spawner := 0, joined := false, joiner := some 0 }
  | .j2 | .j3 => { spawner := 0, joined := true, joiner := some 0 }
  | _ => { spawner := 0, joined := false }

/-- The producer's record at `main`'s place. -/
def recP : Ph → ThreadRec
  | .j3 => { spawner := 0, joined := false, joiner := some 0 }
  | _ => { spawner := 0, joined := false }

/-- A thread at this place uses no sync object: it is not there yet, or joined, or `main` before its
spawns. -/
def quiet : Ph → Bool
  | .none | .jnd | .pre | .one => true
  | _ => false

/-- The producer stored `v`. -/
def hasV : Ph → Bool
  | .v7 | .rdy | .sg | .fin => true
  | _ => false

/-- The producer stored `ready`. -/
def hasR : Ph → Bool
  | .rdy | .sg | .fin => true
  | _ => false

/-- The producer is in or after its `signal`. -/
def sigd : Ph → Bool
  | .sg | .fin => true
  | _ => false

end Ph

/-- A thread's places (module doc). `sz` is the producer's call snapshot inside its `signal`: the
number of the state's writes at the call. -/
structure X where
  ph : Ph := .none
  c : CPh := .out
  e : EPh := .out
  sz : Option Nat := none

abbrev Gh := FLG × X

/-- The threads that may use the `Box`: not the helper, which was joined before it (module doc). -/
def Alive (u : ThreadId) : Prop := u ≠ 1

variable (Lo : Layout)

/-- `v`, from the producer's place: the helper's value, then 4 more. -/
def vOf (x : X) : Nat := if x.ph.hasV then 7 else 3

/-- The mutex's resource: `v` and `ready`, from the producer's place. -/
def R (Y : ThreadId → X) : FAssn :=
  up (pts (Lo.st.ptr.add Lo.xo) 4 (BitVec.ofNat 32 (vOf (Y 3)))) ⋆
    up (@pts Bool Lo.eb.enc (Lo.st.ptr.add Lo.ro) 1 (Y 3).ph.hasR)

/-- The mutex. -/
abbrev L : FLock Gh := FLock.prod Lo.b Lo.mo (R Lo) Lo.c Lo.c_ok

/-- The epoch's, the event's and the mutex's words have three futex keys (one block, three offsets
below the `Box`'s size, `Mem.wordKey_ne_off`). -/
theorem weKey_ne (m : Mem) : Lo.WE.key m ≠ (L Lo).key m := by
  have := Lo.ok; have := Lo.fits
  rw [(L Lo).key_eq]
  exact Mem.wordKey_ne_off (by show Lo.so + 4 ≠ Lo.mo; omega)
    (by show Lo.so + 4 < Lo.mo + 2 ^ 64; omega)
    (by show Lo.mo < Lo.so + 4 + 2 ^ 64; omega) false false

theorem wvKey_ne (m : Mem) : Lo.WV.key m ≠ (L Lo).key m := by
  have := Lo.ok; have := Lo.fits
  rw [(L Lo).key_eq]
  exact Mem.wordKey_ne_off (by show Lo.vo ≠ Lo.mo; omega)
    (by show Lo.vo < Lo.mo + 2 ^ 64; omega) (by show Lo.mo < Lo.vo + 2 ^ 64; omega) false false

theorem key_EV (m : Mem) : Lo.WE.key m ≠ Lo.WV.key m := by
  have := Lo.ok; have := Lo.fits
  exact Mem.wordKey_ne_off (by show Lo.so + 4 ≠ Lo.vo; omega)
    (by show Lo.so + 4 < Lo.vo + 2 ^ 64; omega)
    (by show Lo.vo < Lo.so + 4 + 2 ^ 64; omega) false false

/-- The condition: its place is `X.c`; the producer signals. -/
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
  sx g := g.2.ph = .sg
  sx_set _ _ := Iff.rfl

/-- The event: its place is `X.e`; the bystander waits, `main` sets (from its `set` on: the role stays,
so its joins keep the event's invariant). -/
def E : FEvent Gh where
  W := Lo.WV
  ph g := g.2.e
  set g p := (g.1, { g.2 with e := p })
  ph_set _ _ := rfl
  set_set _ _ _ := rfl
  set_self _ := rfl
  wx g := g.2.ph.isBy = true
  wx_set _ _ := Iff.rfl
  sx g := g.2.ph.setr = true
  sx_set _ _ := Iff.rfl

/-- The threads that run the lock's code: out of the condition's busy code and of the event's
code, and not the producer while it holds the mutex (`Sync/Cond.lean`, `CPh.busy`). -/
def ok (g : Gh) : Prop :=
  (g.2.c).busy = false ∧ g.2.e = .out ∧ g.2.ph ≠ .hl ∧ g.2.ph ≠ .v7

/-- The threads: `main` and the joined helper; then the bystander too, then the producer too. `main`
joins the bystander first (at `j2` it did; `Ph.recB`, `Ph.recP`). -/
def Shape (Y : ThreadId → X) (m : Mem) : Prop :=
  m.threads[0]? = some { spawner := 0, joined := true } ∧
  m.threads[1]? = some { spawner := 0, joined := true, joiner := some 0 } ∧ Y 1 = { ph := .jnd } ∧
  ((m.threads.size = 2 ∧ Y 0 = { ph := .pre } ∧ ∀ u, 2 ≤ u → Y u = {}) ∨
   (m.threads.size = 3 ∧ Y 0 = { ph := .one } ∧
    m.threads[2]? = some { spawner := 0, joined := false } ∧ (Y 2).ph.isBy = true ∧
    ∀ u, 3 ≤ u → Y u = {}) ∨
   (m.threads.size = 4 ∧ (Y 0).ph.isRun = true ∧
    m.threads[2]? = some (Y 0).ph.recB ∧
    (Y 2).ph.isBy = true ∧ m.threads[3]? = some (Y 0).ph.recP ∧
    (Y 3).ph.isProd = true ∧ ∀ u, 4 ≤ u → Y u = {}))

/-- The rest of the invariant (module doc). -/
structure U (G : ThreadId → Gh) (rX : Res) (m : Mem) : Prop where
  shape : Shape (fun u => (G u).2) m
  /-- The helper has ended for the lock. -/
  g1 : (G 1).1.ph = .gone
  rest : Lo.st.Rest rX m
  blk : Lo.st.BlkOk m
  ws : Lo.WS.Ok m Alive
  we : Lo.WE.Ok m Alive
  wv : Lo.WV.Ok m Alive
  cinv : (C Lo).Inv (L Lo) G m
  einv : (E Lo).Inv (L Lo) G m
  /-- The producer does not wait at the condition. -/
  places : ((G 3).2.c).waits = false
  /-- Until the producer signals, the epoch has its first write. -/
  ep1 : (G 3).2.ph.sigd = false → (Lo.WE.hist m).size = 1
  /-- The epoch moves at most once: the producer's one `epoch += 1`, after its post, which
  leaves no room for another post (`incE`, `epS`). This gives the window (`fitsC`). -/
  ep2 : (Lo.WE.hist m).size ≤ 2
  epS : (Lo.WE.hist m).size = 2 → (C Lo).Sated m
  incE : ∀ q n h, (G 3).2.c = .inc q n h → (Lo.WE.hist m).size = 1 ∧ (C Lo).Sated m
  /-- `main` in the condition's critical code: the producer is before its lock. -/
  ent : ((G 0).2.c).crit → (G 3).2.ph = .lk
  /-- The producer holds the mutex between its lock and its store of `ready`. -/
  hold : (G 3).2.ph = .hl ∨ (G 3).2.ph = .v7 → (G 3).1.ph = .holds
  /-- A registration happened before the producer, or before the mutex's release while the
  producer is before its lock (`main` registers holding the mutex). -/
  reg : ∀ j, (C Lo).RegW m j →
    VClock.le ((C Lo).S.hist m)[j]!.clock (m.clocks[3]!) = true ∨
    ((G 3).2.ph = .lk ∧ (((G 0).1.ph = .holds ∧
      VClock.le ((C Lo).S.hist m)[j]!.clock (m.clocks[0]!) = true) ∨
      (L Lo).Before m ((C Lo).S.hist m)[j]!.clock))
  /-- A registered `main` has its registration, and one waiter from it on (the client's history
  fact of `FCond.SigPost.one`). -/
  w1 : ((G 0).2.c).isReg → ∃ j, (C Lo).RegW m j ∧
    ∀ p, j ≤ p → p < ((C Lo).S.hist m).size → FCond.wOf ((C Lo).S.hist m)[p]! = 1
  /-- Inside its `signal`, the producer's call snapshot `n` covers every registration (no
  registration while the producer is past its lock). -/
  snap : ∀ n, (G 3).2.sz = some n → (G 3).2.ph = .sg ∧ ∀ j, (C Lo).RegW m j → j < n
  /-- After the producer's signal, a registered `main` is signalled. -/
  lvc : ((G 0).2.c).waits → (G 3).2.ph = .fin → (C Lo).Signalled m
  /-- After `main`'s `set`, the event is set. -/
  est : (G 0).2.ph.after = true → (E Lo).IsSet m
  /-- A thread waits only at the mutex, the epoch or the event. -/
  q : ∀ w ∈ m.waiters, w.2 = (L Lo).key m ∨ w.2 = Lo.WE.key m ∨ w.2 = Lo.WV.key m
  /-- A thread in the condition's code is `main` in its loop or the producer in `signal`. -/
  xc : ∀ u, (G u).2.c ≠ .out → (G u).2.ph = .run ∨ (G u).2.ph = .sg

variable {Tgt : Type}

/-- The protocol, in strict mode; `kidOf` reads a spawn target: the `Box` of a bystander (`false`) or of
a producer (`true`). -/
def proto (kidOf : Tgt → Option (Bool × Ptr)) : Proto Tgt Gh where
  inv G m := ∃ rX, (L Lo).Inv G rX m ∧ U Lo G rX m
  init tgt g := ∃ b, kidOf tgt = some (b, Lo.st.ptr) ∧
    ∃ rp, plain rp ∧ g = (⟨.out, rp, rnil⟩, { ph := if b then .lk else .bw })
  fin g := g.1.ph = .gone ∧ (g.2.ph = .jnd ∨ g.2.ph = .bf ∨ g.2.ph = .fin) ∧ g.2.c = .out ∧
    g.2.e = .out ∧ ∀ l, g.1.part.shared l = none
  strict := true
  joins g := g.1.ph = .out ∧ (g.2.ph = .jw ∨ g.2.ph = .j3) ∧ g.2.c = .out ∧ g.2.e = .out

variable {Lo}

/-- **The protocol gives the sync objects' environments**, from the globals in its rest. -/
theorem gives {kidOf : Tgt → Option (Bool × Ptr)} : (proto Lo kidOf).Gives Lo.env :=
  fun _ _ ⟨_, hi, hu⟩ => hu.rest.knows hi

/-! ## The state's writes -/

/-- The newest `waiters` when only `main` registers: 1 if it is registered, else 0
(`FCond.Inv.cnt`). -/
theorem wlast {G : ThreadId → Gh} {m : Mem} (hI : (C Lo).Inv (L Lo) G m)
    (h0 : ∀ u, ((G u).2.c).isReg = true → u = 0) :
    FCond.wOf ((C Lo).lastS m) = if ((G 0).2.c).isReg then 1 else 0 := by
  obtain ⟨T, hT, hw, -⟩ := hI.cnt
  rw [hw]
  unfold FCond.nreg
  rw [tsum_congr (h := fun u => if u = 0 then (if ((G 0).2.c).isReg then 1 else 0) else 0)
    (fun u _ => ?_)]
  · rcases Nat.eq_zero_or_pos T with rfl | hT0
    · have : (G 0).2.c = .out := hT 0 (Nat.le_refl _)
      rw [this]; rfl
    · exact tsum_point hT0 _
  · by_cases e : u = 0
    · subst e; rfl
    · simp only [e, ↓reduceIte]
      cases hr : ((G u).2.c).isReg
      · show (if ((G u).2.c).isReg = true then 1 else 0) = 0; rw [hr]; rfl
      · exact absurd (h0 u hr) e

/-! ## The protocol has the lock -/

theorem apS : Lo.WS.ApartL (L Lo).toLockWord := .inr (.inl (by have := Lo.ok; simp [Layout.WS, L, FLock.prod]; omega))
theorem apE : Lo.WE.ApartL (L Lo).toLockWord := .inr (.inl (by have := Lo.ok; simp [Layout.WE, L, FLock.prod]; omega))
theorem apV : Lo.WV.ApartL (L Lo).toLockWord := .inr (.inl (by have := Lo.ok; simp [Layout.WV, L, FLock.prod]; omega))

/-- A byte of the three words is not the mutex's. -/
theorem box_notL {l : Zig.Loc} (h : Lo.BoxW l) : ¬ (L Lo).In l := fun ⟨_, h2, h3⟩ => by
  have := Lo.ok; obtain ⟨-, h5, -⟩ := h; simp [L, FLock.prod] at h2 h3; omega

/-- **`U` after a step that keeps the threads' places (`ph`, `c`, `sz`) and the state's and the
epoch's writes**: the fields that read only these carry over (`places`, `ep1`, `ep2`, `epS`,
`incE`, `ent`, `w1`, `snap`, `lvc`, `xc`). The step gives the others, with `hold`, `reg` and `est`
at the old places and `reg` for the old registrations. -/
theorem U.congrHist {G G' : ThreadId → Gh} {rX rX' : Res} {m m' : Mem} (hu : U Lo G rX m)
    (hX : ∀ u, (G' u).2.ph = (G u).2.ph ∧ (G' u).2.c = (G u).2.c ∧ (G' u).2.sz = (G u).2.sz)
    (hhS : Lo.WS.hist m' = Lo.WS.hist m) (hhE : Lo.WE.hist m' = Lo.WE.hist m)
    (shape : Shape (fun u => (G' u).2) m') (g1 : (G' 1).1.ph = .gone) (rest : Lo.st.Rest rX' m')
    (blk : Lo.st.BlkOk m') (ws : Lo.WS.Ok m' Alive) (we : Lo.WE.Ok m' Alive)
    (wv : Lo.WV.Ok m' Alive)
    (cinv : (C Lo).Inv (L Lo) G' m') (einv : (E Lo).Inv (L Lo) G' m')
    (hold : (G 3).2.ph = .hl ∨ (G 3).2.ph = .v7 → (G' 3).1.ph = .holds)
    (reg : ∀ j, (C Lo).RegW m j →
      VClock.le ((C Lo).S.hist m)[j]!.clock (m'.clocks[3]!) = true ∨
      ((G 3).2.ph = .lk ∧ (((G' 0).1.ph = .holds ∧
        VClock.le ((C Lo).S.hist m)[j]!.clock (m'.clocks[0]!) = true) ∨
        (L Lo).Before m' ((C Lo).S.hist m)[j]!.clock)))
    (est : (G 0).2.ph.after = true → (E Lo).IsSet m')
    (q : ∀ w ∈ m'.waiters, w.2 = (L Lo).key m' ∨ w.2 = Lo.WE.key m' ∨ w.2 = Lo.WV.key m') :
    U Lo G' rX' m' := by
  have hS : (C Lo).S.hist m' = (C Lo).S.hist m := hhS
  refine ⟨shape, g1, rest, blk, ws, we, wv, cinv, einv, by rw [(hX 3).2.1]; exact hu.places,
    fun h => by rw [(hX 3).1] at h; rw [hhE]; exact hu.ep1 h, by rw [hhE]; exact hu.ep2,
    fun h => (FCond.Sated.congr hS).mpr (hu.epS (by rw [← hhE]; exact h)),
    fun q' n h hq => by
      rw [(hX 3).2.1] at hq; rw [hhE]
      exact ⟨(hu.incE q' n h hq).1, (FCond.Sated.congr hS).mpr (hu.incE q' n h hq).2⟩,
    fun h => by rw [(hX 0).2.1] at h; rw [(hX 3).1]; exact hu.ent h,
    fun h => by rw [(hX 3).1] at h; exact hold h,
    fun j hj => by rw [hS, (hX 3).1]; exact reg j ((FCond.RegW.congr hS).mp hj),
    fun h => by
      rw [(hX 0).2.1] at h; obtain ⟨j, hj, hp⟩ := hu.w1 h
      exact ⟨j, (FCond.RegW.congr hS).mpr hj, by rw [hS]; exact hp⟩,
    fun n h => by
      rw [(hX 3).2.2] at h; rw [(hX 3).1]
      exact ⟨(hu.snap n h).1, fun j hj => (hu.snap n h).2 j ((FCond.RegW.congr hS).mp hj)⟩,
    fun h0 h1 => by
      rw [(hX 0).2.1] at h0; rw [(hX 3).1] at h1
      exact (FCond.Signalled.congr hS).mpr (hu.lvc h0 h1),
    fun h => by rw [(hX 0).1] at h; exact est h, q,
    fun u h => by rw [(hX u).2.1] at h; rw [(hX u).1]; exact hu.xc u h⟩

/-- **A step of the lock's code keeps `U`** (`FLock.Fits.stable`). -/
theorem stable (G : ThreadId → Gh) (rX : Res) (m m' : Mem) (t : ThreadId) (p : LPh) (h : Res)
    (hok : ok (G t)) (hn : ((L Lo).ph (G t)).next p = true) (_ : (L Lo).Inv G rX m)
    (hu : U Lo G rX m) (hs : (L Lo).Step t m m')
    (hrel : (L Lo).ph (G t) = .holds → p ≠ .holds → (L Lo).Before m' (m.clocks[t]!))
    (_ : (L Lo).Transfer G rX m m' t p h) : U Lo (upd G t ((L Lo).set (G t) p h)) rX m' := by
  have hna := LPh.ne_away_of_next hn
  have hX : ∀ u, (upd G t ((L Lo).set (G t) p h) u).2 = (G u).2 := fun u => congrFun (FLock.snd_set G t p h) u
  obtain ⟨hwS, hhS⟩ := hu.ws.lockStep hs apS
  obtain ⟨hwE, hhE⟩ := hu.we.lockStep hs apE
  obtain ⟨hwV, hhV⟩ := hu.wv.lockStep hs apV
  refine hu.congrHist (fun u => by rw [hX u]; exact ⟨rfl, rfl, rfl⟩) hhS hhE ?_
    ?_ (hu.rest.congr fun l hl => hs.heap (box_notL hl))
    (hu.blk.lstep rfl hs)
    hwS hwE hwV (hu.cinv.lstep hu.ws hu.we apS apE (weKey_ne Lo m) hok.1 hna (fun _ _ _ => rfl) hs)
    (hu.einv.lstep hu.wv apV (wvKey_ne Lo m) hok.2.1 (fun _ _ _ => rfl) (fun _ _ _ => Iff.rfl)
      (fun _ _ _ => Iff.rfl) hs)
    (fun h1 => ?_) (fun j hj => ?_) (fun h1 => ?_) (fun w hw => ?_)
  · have : (fun u => (upd G t ((L Lo).set (G t) p h) u).2) = fun u => (G u).2 := funext hX
    rw [this]; unfold Shape at *; rw [hs.threads]; exact hu.shape
  · by_cases ht : t = 1
    · subst ht; rw [show (L Lo).ph (G 1) = .gone from hu.g1] at hn; cases p <;> cases hn
    · rw [upd_ne _ _ (Ne.symm ht)]; exact hu.g1
  · by_cases ht : t = 3
    · subst ht; rcases h1 with h1 | h1
      · exact absurd h1 hok.2.2.1
      · exact absurd h1 hok.2.2.2
    · rw [upd_ne _ _ (Ne.symm ht)]; exact hu.hold h1
  · rcases hu.reg j hj with h' | ⟨hlk, h'⟩
    · exact .inl (VClock.le_trans h' (hs.clocks 3))
    · refine .inr ⟨hlk, ?_⟩
      rcases h' with ⟨hh, hle⟩ | hb
      · by_cases ht0 : t = 0
        · subst ht0
          by_cases hp : p = .holds
          · subst hp
            exact .inl ⟨by rw [upd_self]; rfl, VClock.le_trans hle (hs.clocks 0)⟩
          · exact .inr (LockWord.before_le (hrel hh hp) hle)
        · exact .inl ⟨by rw [upd_ne _ _ (Ne.symm ht0)]; exact hh, VClock.le_trans hle (hs.clocks 0)⟩
      · exact .inr (hs.before _ hb)
  · show ((Lo.WV.hist m')[(Lo.WV.hist m').size - 1]!).Val _; rw [hhV]; exact hu.est h1
  · rw [hs.key, hu.we.key_of_addrs hs.addrs, hu.wv.key_of_addrs hs.addrs]
    by_cases hl : w.2 = (L Lo).key m
    · exact .inl hl
    · exact hu.q w ((hs.waiters_mem w hl).mp hw)

/-- A stop keeps `U`: it reads no current thread. -/
theorem atStop {G : ThreadId → Gh} {rX : Res} {m : Mem} (t : ThreadId) (hu : U Lo G rX m) :
    U Lo G rX { m with current := t } :=
  have wordOk : ∀ W : Word 32 4, W.Ok m Alive → W.Ok { m with current := t } Alive :=
    fun _ hw => (hw.fields_native (m' := { m with current := t })
      rfl rfl rfl rfl (fun _ => VClock.le_refl _)).1
  ⟨hu.shape, hu.g1, hu.rest, hu.blk, wordOk _ hu.ws, wordOk _ hu.we, wordOk _ hu.wv,
    hu.cinv.stay (m' := { m with current := t }) rfl rfl rfl rfl rfl (fun _ hw _ => hw)
      (fun _ _ h => h) (Nat.le_refl _) (fun _ => VClock.le_refl _),
    hu.einv.frame (t := t) (fun _ _ => rfl) rfl rfl rfl rfl (fun _ => VClock.le_refl _)
      (Nat.le_refl _) id id
      hu.einv.fresh rfl rfl,
    hu.places, hu.ep1, hu.ep2, hu.epS, hu.incE, hu.ent, hu.hold, hu.reg, hu.w1, hu.snap, hu.lvc,
    hu.est, hu.q, hu.xc⟩

/-- The words' cells are live. -/
theorem box_live {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U Lo G rX m) {l : Zig.Loc}
    (hl : Lo.BoxW l) : m.heap l ≠ none := by
  rcases Lo.box_cases hl with h | h | h
  · exact hu.ws.cellIn h
  · exact hu.we.cellIn h
  · exact hu.wv.cellIn h

/-- Transport the protocol invariant using a native framed step and the three words'
validity and exact history. -/
theorem U_frame_native {G : ThreadId → Gh} {rX rX' : Res} {m m' : Mem} {t : ThreadId} {g : Gh}
    {hF : Heap} (hu : U Lo G rX m) (hs : FStepIn hF m m')
    (hwL : ∀ x, (L Lo).o ≤ x → x < (L Lo).o + 4 → hF ((L Lo).b, x) ≠ none)
    (hwB : ∀ l, Lo.BoxW l → hF l ≠ none)
    (hok : ∀ i l, (L Lo).Loc m i l → l.len = 4) (hrest : Lo.st.Rest rX' m') (hbk : Lo.st.BlkOk m')
    (hwS : Lo.WS.Ok m' Alive) (hwE : Lo.WE.Ok m' Alive) (hwV : Lo.WV.Ok m' Alive)
    (hhS : Lo.WS.hist m' = Lo.WS.hist m)
    (hhE : Lo.WE.hist m' = Lo.WE.hist m)
    (hhV : Lo.WV.hist m' = Lo.WV.hist m)
    (hX : g.2 = (G t).2) (hph : g.1.ph = (G t).1.ph) : U Lo (upd G t g) rX' m' := by
  have hX' : ∀ u, (upd G t g u).2 = (G u).2 := fun u => by
    by_cases e : u = t
    · subst e; rw [upd_self, hX]
    · rw [upd_ne _ _ e]
  have hP' : ∀ u, (upd G t g u).1.ph = (G u).1.ph := fun u => by
    by_cases e : u = t
    · subst e; rw [upd_self, hph]
    · rw [upd_ne _ _ e]
  have hkE : Lo.WE.key m' = Lo.WE.key m := hu.we.key_of_addrs hs.addrs
  have hkV : Lo.WV.key m' = Lo.WV.key m := hu.wv.key_of_addrs hs.addrs
  obtain ⟨_, hb₀, -⟩ := hu.blk
  have hkL : (L Lo).key m' = (L Lo).key m := (L Lo).key_of_addrs hs.addrs hb₀
  refine hu.congrHist (fun u => by rw [hX' u]; exact ⟨rfl, rfl, rfl⟩) hhS hhE ?_
    (by rw [hP']; exact hu.g1) hrest hbk hwS hwE hwV
    (hu.cinv.other (t := t) (g' := g) (congrArg (·.c) hX) (fun _ => hph)
      (fun _ h => by show g.1.ph = _; rw [hph]; exact h)
      (fun h => by show g.2.ph = .sg; rw [hX]; exact h) hhS hhE hkE hkL (by rw [hs.waiters])
      (fun w hw _ => .inl (by rw [hs.waiters] at hw; exact hw))
      (fun _ _ _ h => by rw [hs.woken]; exact h) (Nat.le_of_eq (by rw [hs.threads])) hs.clock)
    (hu.einv.frame (fun u hu => upd_ne _ _ hu) (by rw [upd_self]; exact congrArg (·.e) hX)
      (by rw [upd_self]; exact hph) hhV hs.waiters hs.clock (Nat.le_of_eq (by rw [hs.threads]))
      (fun h => by rw [upd_self]; show g.2.ph.isBy = true; rw [hX]; exact h)
      (fun h => by rw [upd_self]; show g.2.ph.setr = true; rw [hX]; exact h)
      (hu.einv.fresh.fstep hs (fun x h1 h2 => hwB _ (Lo.wv_box ⟨rfl, h1, h2⟩))
        (fun i l hl => (hu.wv.loc i l hl).1)) hkV hkL)
    (fun h1 => by rw [hP']; exact hu.hold h1) (fun j hj => ?_) (fun h1 => ?_)
    (fun w hw => by rw [hs.waiters] at hw; rw [hkL, hkE, hkV]; exact hu.q w hw)
  · have : (fun u => (upd G t g u).2) = fun u => (G u).2 := funext hX'
    rw [this]; unfold Shape at *; rw [hs.threads]; exact hu.shape
  · rw [hP']
    rcases hu.reg j hj with h' | ⟨hlk, h'⟩
    · exact .inl (VClock.le_trans h' (hs.clock 3))
    · refine .inr ⟨hlk, ?_⟩
      rcases h' with ⟨hh, hle⟩ | hb
      · exact .inl ⟨hh, VClock.le_trans hle (hs.clock 0)⟩
      · obtain ⟨i, l, hl, hle⟩ := hb
        obtain ⟨j, hl'⟩ := (LockWord.loc_fstep (L := (L Lo).toLockWord) hs hwL hok l).mpr ⟨i, hl⟩
        exact .inr ⟨j, l, hl', hle⟩
  · show ((Lo.WV.hist m')[(Lo.WV.hist m').size - 1]!).Val _; rw [hhV]; exact hu.est h1

/-- One of the three shared words. -/
def Three (Lo : Layout) (W : Word 32 4) : Prop := W = Lo.WS ∨ W = Lo.WE ∨ W = Lo.WV

/-- The three words are a family of words in the rest (`StructLo.Words`: `.box`, `.apart`,
`.word`, `.b`). -/
theorem threeW : Lo.st.Words (Three Lo) := by
  have := Lo.ok
  rintro _ (rfl | rfl | rfl)
  · exact ⟨rfl, by show Lo.so % 4 = 0; omega, fun _ => Lo.ws_box⟩
  · exact ⟨rfl, by show (Lo.so + 4) % 4 = 0; omega, fun _ => Lo.we_box⟩
  · exact ⟨rfl, by show Lo.vo % 4 = 0; omega, fun _ => Lo.wv_box⟩

/-- **A step of `t` on its own part keeps `U`** (an `FStepIn` that keeps the mutex's word and the
rest, `FLock.Inv.wp_liftM`), with `t`'s new ghost value `g` at the same places (a new part or
held resource); the lock's invariant after it (with any ghost values `G'`) pins the `Box`. -/
theorem U_stepIn {G G₀ G' : ThreadId → Gh} {rX : Res} {m m' : Mem} {t : ThreadId} {g : Gh}
    (hu : U Lo G rX m) (hi : (L Lo).Inv G₀ rX m)
    (hs : FStepIn (rsum ((L Lo).wordR m) rX).heap.erase m m') (hi' : (L Lo).Inv G' rX m')
    (hX : g.2 = (G t).2) (hph : g.1.ph = (G t).1.ph) : U Lo (upd G t g) rX m' := by
  have hcs := StructLo.cells_same hu.blk hi' hu.rest
  have facts : ∀ (W : Word 32 4), (∀ l, W.In l → Lo.BoxW l) → W.Ok m Alive →
      W.Ok m' Alive ∧ W.hist m' = W.hist m := by
    intro W hW hw
    have hcover : ∀ l, W.In l →
        (rsum ((L Lo).wordR m) rX).heap.erase l ≠ none :=
      fun l hl => StructLo.frame_rest (StructLo.rest_W hu.rest (fun _ => box_live hu) (hW l hl))
    have hnorm : ∀ l, W.In l →
        (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm := by
      intro l hl
      rw [hcs l (hW l hl)]
    exact ⟨hw.fstep hs hcover hnorm, Word.hist_fstep hw hs hcover hnorm⟩
  obtain ⟨hwS, hhS⟩ := facts _ (fun _ => Lo.ws_box) hu.ws
  obtain ⟨hwE, hhE⟩ := facts _ (fun _ => Lo.we_box) hu.we
  obtain ⟨hwV, hhV⟩ := facts _ (fun _ => Lo.wv_box) hu.wv
  exact U_frame_native hu hs
    (fun x h1 h2 => StructLo.frame_word hi h1 h2)
    (fun l hl => StructLo.frame_rest (StructLo.rest_W hu.rest (fun _ => box_live hu) hl))
    (fun i l hl => (hi.w.loc.ok i l hl).1)
    (hu.rest.congr hcs) (StructLo.blk_of hi' hu.rest) hwS hwE hwV hhS hhE hhV hX hph

/-- Transport an own-part step that keeps the word's cells (up to `Cell.norm`). -/
theorem U_own_native {G : ThreadId → Gh} {rY : Res} {m m' : Mem} {t : ThreadId} {g : Gh}
    {W : Word 32 4} (hW3 : W = Lo.WS ∨ W = Lo.WE ∨ W = Lo.WV)
    (hu : U Lo G (rsum (W.cellsR m) rY) m) (hi : (L Lo).Inv G (rsum (W.cellsR m) rY) m)
    (hY : ∀ l, W.In l → rY.heap l = none)
    (hs : FStepIn (rsum ((L Lo).wordR m) (rsum (W.cellsR m) rY)).heap.erase m m')
    (hcW : ∀ l, W.In l → (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm)
    (hi' : (L Lo).Inv (upd G t g) (rsum (W.cellsR m') rY) m')
    (hX : g.2 = (G t).2) (hph : g.1.ph = (G t).1.ph) :
    U Lo (upd G t g) (rsum (W.cellsR m') rY) m' := by
  have hWb := (threeW (Lo := Lo)).box hW3
  obtain ⟨hbk', hcs⟩ := hu.rest.word_cells hu.blk hi'
  have hrest := StructLo.Rest.step (S := Lo.st) hWb hu.rest rfl hY hcs
  have facts : ∀ W', (W' = Lo.WS ∨ W' = Lo.WE ∨ W' = Lo.WV) →
      W'.Ok m' Alive ∧ W'.hist m' = W'.hist m := by
    intro W' hW'
    have hw : W'.Ok m Alive := by
      rcases hW' with rfl | rfl | rfl
      · exact hu.ws
      · exact hu.we
      · exact hu.wv
    have hcover : ∀ l, W'.In l →
        (rsum ((L Lo).wordR m) (rsum (W.cellsR m) rY)).heap.erase l ≠ none :=
      fun l hl => StructLo.frame_rest
        (StructLo.rest_W hu.rest (fun _ => box_live hu) ((threeW (Lo := Lo)).box hW' l hl))
    have hnorm : ∀ l, W'.In l →
        (m'.heap l).map Cell.norm = (m.heap l).map Cell.norm := by
      rcases (threeW (Lo := Lo)).apart hW3 hW' with rfl | hap
      · exact hcW
      · intro l hl
        rw [hcs l ((threeW (Lo := Lo)).box hW' l hl) (hap l hl)]
    exact ⟨hw.fstep hs hcover hnorm, Word.hist_fstep hw hs hcover hnorm⟩
  obtain ⟨hwS, hhS⟩ := facts _ (.inl rfl)
  obtain ⟨hwE, hhE⟩ := facts _ (.inr (.inl rfl))
  obtain ⟨hwV, hhV⟩ := facts _ (.inr (.inr rfl))
  exact U_frame_native hu hs
    (fun x h1 h2 => StructLo.frame_word hi h1 h2)
    (fun l hl => StructLo.frame_rest (StructLo.rest_W hu.rest (fun _ => box_live hu) hl))
    (fun i l hl => (hi.w.loc.ok i l hl).1) hrest hbk'
    hwS hwE hwV hhS hhE hhV hX hph

/-! ## A step of the condition's or the event's code, as the rest sees it -/

theorem three_o {W : Word 32 4} (h : Three Lo W) : Lo.so ≤ W.o := by
  have := Lo.ok
  rcases h with rfl | rfl | rfl <;> simp [Layout.WS, Layout.WE, Layout.WV] <;> omega

theorem three_ap {W : Word 32 4} (h : Three Lo W) : W.ApartL (L Lo).toLockWord := by
  rcases h with rfl | rfl | rfl
  · exact apS
  · exact apE
  · exact apV

/-- An access at one of the three words is in the `Box` past the mutex (`StructLo.Words.fp`). -/
theorem three_fp {e : FootprintEntry} {W : Word 32 4} (hW : Three Lo W)
    (h : e.block = W.b ∧ e.off = W.o ∧ e.len = 4) : e.block = Lo.b ∧ Lo.so ≤ e.off :=
  (threeW (Lo := Lo)).fp (fun _ => three_o) hW h

/-! ## The threads' places -/

theorem ne_VS : Lo.WV ≠ Lo.WS := fun h => by
  have h1 : Lo.vo = Lo.so := congrArg Word.o h
  have := Lo.ok; omega

theorem ne_VE : Lo.WV ≠ Lo.WE := fun h => by
  have h1 : Lo.vo = Lo.so + 4 := congrArg Word.o h
  have := Lo.ok; omega

/-- The threads' shape after a step that keeps every program place and the `X` of a thread that uses no
sync object (`Ph.quiet`). -/
theorem Shape.congr {Y Y' : ThreadId → X} {m m' : Mem} (h : Shape Y m)
    (hth : m'.threads = m.threads) (hph : ∀ u, (Y' u).ph = (Y u).ph)
    (hfr : ∀ u, (Y u).ph.quiet = true → (Y u).c = .out → (Y u).e = .out → Y' u = Y u) :
    Shape Y' m' := by
  have hq : ∀ {u : ThreadId} {p : Ph}, p.quiet = true → Y u = { ph := p } → Y' u = { ph := p } :=
    fun {u p} hp h => by rw [hfr u (by rw [h]; exact hp) (by rw [h]) (by rw [h]), h]
  have hn : ∀ {u : ThreadId}, Y u = {} → Y' u = {} := hq (p := .none) rfl
  unfold Shape
  rw [hth, hph 0, hph 2, hph 3]
  obtain ⟨h0, h1, hj, h⟩ := h
  refine ⟨h0, h1, hq rfl hj, ?_⟩
  rcases h with ⟨hs, hy, hu⟩ | ⟨hs, hy, hr, hb, hu⟩ | ⟨hs, hy, hr, hb, hr3, hp, hu⟩
  · exact .inl ⟨hs, hq rfl hy, fun u h => hn (hu u h)⟩
  · exact .inr (.inl ⟨hs, hq rfl hy, hr, hb, fun u h => hn (hu u h)⟩)
  · exact .inr (.inr ⟨hs, hy, hr, hb, hr3, hp, fun u h => hn (hu u h)⟩)

/-- Which places each thread can have. -/
theorem Shape.places {Y : ThreadId → X} {m : Mem} (h : Shape Y m) (u : ThreadId) :
    (u = 0 ∧ ((Y 0).ph = .pre ∨ (Y 0).ph = .one ∨ (Y 0).ph.isRun = true)) ∨
      (u = 1 ∧ (Y 1).ph = .jnd) ∨ (u = 2 ∧ ((Y 2).ph = .none ∨ (Y 2).ph.isBy = true)) ∨
      (u = 3 ∧ ((Y 3).ph = .none ∨ (Y 3).ph.isProd = true)) ∨ (Y u).ph = .none := by
  obtain ⟨-, -, hj, h⟩ := h
  rcases (by unfold ThreadId at *; omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ 4 ≤ u) with
    rfl | rfl | rfl | rfl | h4
  · refine .inl ⟨rfl, ?_⟩
    rcases h with ⟨-, hy, -⟩ | ⟨-, hy, -⟩ | ⟨-, hy, -⟩
    · exact .inl (by rw [hy])
    · exact .inr (.inl (by rw [hy]))
    · exact .inr (.inr hy)
  · exact .inr (.inl ⟨rfl, by rw [hj]⟩)
  · refine .inr (.inr (.inl ⟨rfl, ?_⟩))
    rcases h with ⟨-, -, hu⟩ | ⟨-, -, -, hb, -⟩ | ⟨-, -, -, hb, -⟩
    · exact .inl (by rw [hu 2 (Nat.le_refl _)])
    · exact .inr hb
    · exact .inr hb
  · refine .inr (.inr (.inr (.inl ⟨rfl, ?_⟩)))
    rcases h with ⟨-, -, hu⟩ | ⟨-, -, -, -, hu⟩ | ⟨-, -, -, -, -, hp, -⟩
    · exact .inl (by rw [hu 3 (by decide)])
    · exact .inl (by rw [hu 3 (Nat.le_refl _)])
    · exact .inr hp
  · refine .inr (.inr (.inr (.inr ?_)))
    rcases h with ⟨-, -, hu⟩ | ⟨-, -, -, -, hu⟩ | ⟨-, -, -, -, -, -, hu⟩ <;>
      rw [hu u (by unfold ThreadId at *; omega)]

/-- Only the producer (thread 3) is at a producer's place. -/
theorem Shape.prod {Y : ThreadId → X} {m : Mem} (h : Shape Y m) {u : ThreadId}
    (hp : (Y u).ph.isProd = true) : u = 3 := by
  rcases h.places u with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, -⟩ | h
  · rcases h with h | h | h
    · rw [h] at hp; cases hp
    · rw [h] at hp; cases hp
    · revert h hp; cases (Y 0).ph <;> decide
  · rw [h] at hp; cases hp
  · rcases h with h | h
    · rw [h] at hp; cases hp
    · revert h hp; cases (Y 2).ph <;> decide
  · rfl
  · rw [h] at hp; cases hp

/-- Only the bystander (thread 2) is at a bystander's place. -/
theorem Shape.by2 {Y : ThreadId → X} {m : Mem} (h : Shape Y m) {u : ThreadId}
    (hp : (Y u).ph.isBy = true) : u = 2 := by
  rcases h.places u with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, -⟩ | ⟨rfl, h⟩ | h
  · rcases h with h | h | h
    · rw [h] at hp; cases hp
    · rw [h] at hp; cases hp
    · revert h hp; cases (Y 0).ph <;> decide
  · rw [h] at hp; cases hp
  · rfl
  · rcases h with h | h
    · rw [h] at hp; cases hp
    · revert h hp; cases (Y 3).ph <;> decide
  · rw [h] at hp; cases hp

/-- Only `main` (thread 0) is at a place of `main` after its spawns. -/
theorem Shape.zero {Y : ThreadId → X} {m : Mem} (h : Shape Y m) {u : ThreadId}
    (hp : (Y u).ph.isRun = true) : u = 0 := by
  rcases h.places u with ⟨rfl, -⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | h
  · rfl
  · rw [h] at hp; cases hp
  · rcases h with h | h
    · rw [h] at hp; cases hp
    · revert h hp; cases (Y 2).ph <;> decide
  · rcases h with h | h
    · rw [h] at hp; cases hp
    · revert h hp; cases (Y 3).ph <;> decide
  · rw [h] at hp; cases hp

/-- A thread in the condition's code is out of the event's code (`xc`, `FEvent.wx`, `FEvent.sx`). -/
theorem U.e_out {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U Lo G rX m) {u : ThreadId}
    (hc : (G u).2.c ≠ .out) : (G u).2.e = .out := by
  have hx := hu.xc u hc
  have hb : (G u).2.ph.isBy = true → False := fun h => by
    rcases hx with h' | h' <;> rw [h'] at h <;> cases h
  cases he : (G u).2.e with
  | out => rfl
  | w0 => exact (hb (hu.einv.wx u (Or.inl he))).elim
  | w1 => exact (hb (hu.einv.wx u (Or.inr he))).elim
  | sw | sd =>
    have h : (G u).2.ph.setr = true :=
      hu.einv.sx u (by show ((G u).2.e).Setting; simp [EPh.Setting, he])
    rcases hx with h' | h' <;> rw [h'] at h <;> cases h

/-- Only `main` waits at the condition (`xc`, `places`). -/
theorem U.wait0 {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U Lo G rX m) {u : ThreadId}
    (h : ((G u).2.c).waits = true) : u = 0 := by
  rcases hu.xc u (fun hc => by rw [hc] at h; cases h) with h' | h'
  · exact hu.shape.zero (by show (G u).2.ph.isRun = true; rw [h']; rfl)
  · have := hu.shape.prod (u := u) (by show (G u).2.ph.isProd = true; rw [h']; rfl)
    subst this
    rw [hu.places] at h; cases h

/-- The helper is out of the condition's code and has ended for the lock: a thread that is live for the
condition is not it. -/
theorem U.alive_c {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U Lo G rX m) {u : ThreadId}
    (h : (C Lo).Live (L Lo) (G u)) : Alive u := fun e => by
  subst e
  have hj : (G 1).2 = { ph := .jnd } := hu.shape.2.2.1
  exact h (by show (G 1).2.c = _; rw [hj]) hu.g1

/-- The helper has no role at the event. -/
theorem U.alive_e {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U Lo G rX m) {u : ThreadId}
    (h : (E Lo).Live (G u)) : Alive u := fun e => by
  subst e
  have hj : (G 1).2 = { ph := .jnd } := hu.shape.2.2.1
  rcases h.1 with h | h | h
  · have h : (G 1).2.ph.isBy = true := h
    rw [hj] at h; cases h
  · have h : (G 1).2.ph.setr = true := h
    rw [hj] at h; cases h
  · exact h.elim

/-- Only the producer, in its `signal`, is at a signaller's place (`FCond.Inv.sx`). -/
theorem U.sig1 {G : ThreadId → Gh} {rX : Res} {m : Mem} (hu : U Lo G rX m) {u : ThreadId}
    (h : ((G u).2.c).sig = true) : u = 3 ∧ (G u).2.ph = .sg := by
  have h2 : (G u).2.ph = .sg := hu.cinv.sx u h
  exact ⟨hu.shape.prod (by show (G u).2.ph.isProd = true; rw [h2]; rfl), h2⟩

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
    (hpost : ∀ sh c q n h, (C Lo).ph (G t) = .sl sh c → p = .inc q n h →
      ((C Lo).S.hist m').size = ((C Lo).S.hist m).size + 1)
    (hI : (C Lo).Inv (L Lo) (upd G t ((L Lo).set ((C Lo).set (G t) p) q h)) m') :
    U Lo (upd G t ((L Lo).set ((C Lo).set (G t) p) q h)) (rsum (W.cellsR m') rY) m' := by
  have hW3 : Three Lo W := hW.imp id .inl
  -- what the step does to the memory (`FCond.MStep.*`)
  have hth := hs.threads
  have hclk := hs.clocks
  have hcells : ∀ l, ¬ W.In l → m'.heap l = m.heap l := fun _ h => hs.cells h
  have hblk : Lo.st.BlkOk m → Lo.st.BlkOk m' := fun h => h.of_block fun _ _ hb => hs.block hb
  have hfp : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨ (e.block = Lo.b ∧ Lo.so ≤ e.off) := fun _ he =>
    (hs.fp he).imp_right fun h => h.elim (three_fp hW3) (three_fp (.inr (.inl rfl)))
  have hbef : ∀ c, (L Lo).Before m c → (L Lo).Before m' c := fun _ ⟨i, l, hl, hc⟩ =>
    ⟨i, l, hs.lockLoc (three_ap hW3) apE hl, hc⟩
  have hwt : ∀ w ∈ m'.waiters, w ∈ m.waiters ∨ w = (t, Lo.WE.key m) := fun _ hw => hs.waiters hw
  have hkE : Lo.WE.key m' = Lo.WE.key m := hs.key hu.we
  have hkV : Lo.WV.key m' = Lo.WV.key m := hs.key hu.wv
  have hkL : (L Lo).key m' = (L Lo).key m :=
    let ⟨_, hb₀, _⟩ := hu.blk; (L Lo).key_of_addrs hs.addrs hb₀
  have hwd := fun W' (hW' : Three Lo W') (h : W'.Ok m Alive) =>
    hs.word h ((threeW (Lo := Lo)).word hW3 hW')
      ((threeW (Lo := Lo)).word (V := Lo.WE) (.inr (.inl rfl)) hW')
  have hok3 := fun W' (hW' : Three Lo W') (h : W'.Ok m Alive) => (hwd W' hW' h).1
  have hhist := fun W' (hW' : Three Lo W') (h : W'.Ok m Alive) => (hwd W' hW' h).2
  have hn' : CPh.Next ((G t).2.c) p := hn
  -- the new ghost values
  obtain ⟨G', hG'⟩ : ∃ G', G' = upd G t ((L Lo).set ((C Lo).set (G t) p) q h) := ⟨_, rfl⟩
  rw [← hG'] at hI ⊢
  have hG : ∀ u, u ≠ t → G' u = G u := fun u hu => by rw [hG']; exact upd_ne _ _ hu
  have hXt : (G' t).2 = { (G t).2 with c := p } := by rw [hG', upd_self]; rfl
  have hLt : (G' t).1.ph = q := by rw [hG', upd_self]; rfl
  have hph : ∀ u, (G' u).2.ph = (G u).2.ph ∧ (G' u).2.e = (G u).2.e ∧
      (G' u).2.sz = (G u).2.sz := fun u => by
    by_cases e : u = t
    · subst e; rw [hXt]; exact ⟨rfl, rfl, rfl⟩
    · rw [hG u e]; exact ⟨rfl, rfl, rfl⟩
  have hcw : ∀ u, ((G' u).2.c).waits = true → ((G u).2.c).waits = true := fun u hw => by
    by_cases e : u = t
    · subst e; rw [hXt] at hw; exact CPh.Next.waits hn hw
    · rwa [hG u e] at hw
  have hcc : ∀ u, ((G' u).2.c).crit = true → ((G u).2.c).crit = true := fun u hw => by
    by_cases e : u = t
    · subst e; rw [hXt] at hw; exact CPh.Next.crit hn hw
    · rwa [hG u e] at hw
  have hinc : p.sig = true → (G t).2.ph = .sg := fun hp => by
    have := hI.sx t (by show ((G' t).2.c).sig = true; rw [hXt]; exact hp)
    have h2 : (G' t).2.ph = .sg := this
    rw [(hph t).1] at h2; exact h2
  -- only `main` registers, from its critical code (the producer is then before its lock)
  have hr0' : ∀ u, ((G' u).2.c).isReg = true → u = 0 := fun u hr =>
    hu.wait0 (hcw u (CPh.isReg_waits hr))
  have hwl := wlast hu.cinv fun u hr => hu.wait0 (CPh.isReg_waits hr)
  have hwl' := wlast hI hr0'
  have henter : ((G' 0).2.c).isReg = true → ((G 0).2.c).isReg = false →
      t = 0 ∧ ((G 0).2.c).crit = true := fun h1 h2 => by
    by_cases et : t = 0
    · subst et; rw [hXt] at h1; exact ⟨rfl, hn'.crit_of_reg h1 h2⟩
    · rw [hG 0 (Ne.symm et)] at h1; rw [h1] at h2; cases h2
  have hnoreg : (G 3).2.ph ≠ .lk → ((G' 0).2.c).isReg = true → ((G 0).2.c).isReg = true :=
    fun hl h1 => by
      cases h2 : ((G 0).2.c).isReg
      · exact absurd (hu.ent (henter h1 h2).2) hl
      · rfl
  -- the state's writes: the same, or the stepping thread's new write
  have hpos : 0 < ((C Lo).S.hist m).size := hu.cinv.spos
  have hSh : (C Lo).S.hist m' = (C Lo).S.hist m ∨
      ∃ x : Word.Entry, x.clock = m'.clocks[t]! ∧
        (C Lo).S.hist m' = ((C Lo).S.hist m).push x := by
    rcases (hs.word_rmw hu.ws ((threeW (Lo := Lo)).word hW3 (.inl rfl))
      ((threeW (Lo := Lo)).word (V := Lo.WE) (.inr (.inl rfl)) (.inl rfl))).2 with e | ⟨-, ord, v, e⟩
    · exact .inl e
    · exact .inr ⟨_, rfl, e⟩
  have hwx : ∀ x, (C Lo).S.hist m' = ((C Lo).S.hist m).push x →
      FCond.wOf x = if ((G' 0).2.c).isReg then 1 else 0 := fun x e => by
    rw [← FCond.lastS_push e]; exact hwl'
  have hwle : (G 3).2.ph ≠ .lk → ∀ x, (C Lo).S.hist m' = ((C Lo).S.hist m).push x →
      FCond.wOf x ≤ FCond.wOf ((C Lo).lastS m) := fun hl x e => by
    rw [hwx x e, hwl]
    cases h1 : ((G' 0).2.c).isReg
    · simp
    · simp [hnoreg hl h1]
  -- `signals = waiters` stays while the producer is past its lock
  have hSW : (G 3).2.ph ≠ .lk → (C Lo).Sated m → (C Lo).Sated m' := fun hl hsw => by
    rcases hSh with e | ⟨x, -, e⟩
    · exact (FCond.Sated.congr e).mpr hsw
    · exact hI.sated_push hpos e hsw (hwle hl x e)
  -- the epoch's writes: the same, or the `epoch += 1` of a signaller at `inc`
  have hEp' : Lo.WE.hist m' = Lo.WE.hist m ∨
      ∃ q n h', (G t).2.c = .inc q n h' ∧ p = .wk n q h' := hEp
  have hEh : Lo.WE.hist m' = Lo.WE.hist m ∨ ∃ x, Lo.WE.hist m' = (Lo.WE.hist m).push x :=
    (hhist _ (.inr (.inl rfl)) hu.we).imp_right fun ⟨_, x, e⟩ => ⟨x, e⟩
  -- the lock place of `t` changes only for a waiter
  have hlq : (L Lo).ph (G t) ≠ (G' t).1.ph →
      ((L Lo).ph (G t) = .out ∨ (L Lo).ph (G t) = .away) ∧
        (q = .out ∨ (q = .away ∧ p.waits = true)) := fun hne => by
    rcases hq with ⟨rfl, -⟩ | ⟨h1, h2, -⟩
    · exact absurd hLt.symm hne
    · exact ⟨h1.imp_right And.left, h2⟩
  have hV : Lo.WV.hist m' = Lo.WV.hist m := by
    rcases hhist _ (.inr (.inr rfl)) hu.wv with e | ⟨e, -⟩
    · exact e
    · rcases hW with rfl | rfl
      · exact absurd e ne_VS
      · exact absurd e ne_VE
  have hVW : ∀ l, Lo.WV.In l → ¬ W.In l := by
    rcases (threeW (Lo := Lo)).apart hW3 (.inr (.inr rfl)) with heq | hap
    · rcases hW with rfl | rfl
      · exact False.elim (ne_VS heq)
      · exact False.elim (ne_VE heq)
    · exact hap
  have hoff : ∀ x, W.o ≤ x → x < W.o + 4 → (Lo.WV.cellsR m).heap.erase (W.b, x) = none := by
    intro x h1 h2
    have hn : ¬ Lo.WV.In (W.b, x) := fun hl => hVW _ hl ⟨rfl, h1, h2⟩
    simp [FHeap.erase, Word.cellsR, cellsAt_none hn]
  obtain ⟨σ, hA⟩ := hs.atomics (Lo.WV.cellsR m).heap.erase hoff
  have hFV : Lo.WV.Fresh m' := Word.Fresh.amap
    (m := { m with current := t }) (m' := { m' with current := t }) hu.einv.fresh hA hs.nextMsg
    (fun x h1 h2 => by
      have hcell := cellsAt_some (W := Lo.WV.In) (l := (Lo.WV.b, x)) ⟨rfl, h1, h2⟩
        (hu.wv.cellIn ⟨rfl, h1, h2⟩) (m := m)
      intro hnone
      exact hcell (Option.map_eq_none_iff.mp hnone))
    (fun i l hl => (hu.wv.loc i l hl).1)
  -- a new waiter in the futex queue is `t` at the epoch, registered
  have hnw : ∀ w ∈ m'.waiters, w ∈ m.waiters ∨ (w = (t, Lo.WE.key m) ∧ ((G t).2.c).waits = true) :=
    fun w hw => by
      rcases hwt w hw with h' | rfl
      · exact .inl h'
      · obtain ⟨i, jr, e, h1, -⟩ := hI.q _ hw hkE.symm
        refine .inr ⟨rfl, hcw t ?_⟩
        have : (G' t).2.c = _ := h1
        rw [this]; rfl
  refine ⟨?_, ?_,
      StructLo.Rest.step (S := Lo.st) ((threeW (Lo := Lo)).box hW3) hu.rest rfl hY fun l _ hw => hcells l hw,
    hblk hu.blk, hok3 _ (.inl rfl) hu.ws, hok3 _ (.inr (.inl rfl)) hu.we,
    hok3 _ (.inr (.inr rfl)) hu.wv, hI, ?_, ?_, fun h1 => ?_, ?_, fun h2 => ?_,
    fun q' n h' hq' => ?_, fun h0 => ?_, fun h1 => ?_, fun j hj => ?_, fun h0 => ?_,
    fun n hn => ?_, fun h0 h1 => ?_, fun h1 => ?_, fun w hw => ?_, fun u hu' => ?_⟩
  · -- shape
    refine Shape.congr hu.shape hth (fun u => (hph u).1) fun u hq' hc _ => ?_
    by_cases e : u = t
    · subst e
      have hp : p = .out := by
        rcases CPh.Next.of_out (hc ▸ hn') with h' | h'
        · exact h'
        · rw [show (G u).2.ph = .sg from hinc h'] at hq'; cases hq'
      rw [hXt, hp, ← hc]
    · rw [hG u e]
  · -- g1
    by_cases e : t = 1
    · subst e
      by_cases hl : (L Lo).ph (G 1) = (G' 1).1.ph
      · rw [← hl]; exact hu.g1
      · obtain ⟨h2, -⟩ := hlq hl
        rcases h2 with h2 | h2 <;> rw [show (L Lo).ph (G 1) = .gone from hu.g1] at h2 <;> cases h2
    · rw [hG 1 (Ne.symm e)]; exact hu.g1
  · -- the event's invariant
    refine hu.einv.other (fun u hu => hG u hu) (hph t).2.1 (fun hne => ?_) hV (fun w hw => ?_)
      hclk (Nat.le_of_eq (by rw [hth])) (fun h' => by show Ph.isBy _ = true; rw [(hph t).1]; exact h')
      (fun h' => by show Ph.setr _ = true; rw [(hph t).1]; exact h') hFV hkV hkL
    · by_cases hl : (L Lo).ph (G' t) = (L Lo).ph (G t)
      · exact .inl hl
      · obtain ⟨-, hq'⟩ := hlq (Ne.symm hl)
        rcases hq' with hq' | ⟨-, hw⟩
        · exact .inr (hLt.trans hq')
        · exact absurd (hu.e_out (fun hc => by
            rcases CPh.Next.of_out (hc ▸ hn') with h' | h'
            · rw [h'] at hw; cases hw
            · rw [CPh.sig_waits h'] at hw; cases hw)) hne
    · rcases hnw w hw with h' | ⟨rfl, hw'⟩
      · exact .inl h'
      · refine .inr ⟨rfl, key_EV Lo m, fun he => ?_⟩
        have := hu.e_out (u := t) (fun hc => by rw [hc] at hw'; cases hw')
        rw [show (E Lo).ph (G t) = (G t).2.e from rfl, this] at he; cases he
  · -- places
    cases hw : ((G' 3).2.c).waits
    · rfl
    · have := hcw 3 hw; rw [hu.places] at this; cases this
  · -- ep1
    rw [(hph 3).1] at h1
    rcases hEp' with e | ⟨_, _, _, e, -⟩
    · rw [e]; exact hu.ep1 h1
    · obtain ⟨rfl, h3⟩ := hu.sig1 (u := t) (by rw [e]; rfl)
      rw [h3] at h1; cases h1
  · -- ep2: the epoch moves only at the producer's `inc`, with one write (`incE`)
    rcases hEp' with e | ⟨q₀, n₀, h₀, e, -⟩
    · rw [e]; exact hu.ep2
    · obtain ⟨rfl, -⟩ := hu.sig1 (u := t) (by rw [e]; rfl)
      have h1 := (hu.incE q₀ n₀ h₀ e).1
      rcases hEh with e' | ⟨x, e'⟩ <;> rw [e'] <;> simp [h1]
  · -- epS
    rcases hEp' with e | ⟨q₀, n₀, h₀, e, -⟩
    · rw [e] at h2
      have hl : (G 3).2.ph ≠ .lk := fun hl => by
        have := hu.ep1 (by rw [hl]; rfl); omega
      exact hSW hl (hu.epS h2)
    · obtain ⟨rfl, hsg⟩ := hu.sig1 (u := t) (by rw [e]; rfl)
      have hinc1 := hu.incE q₀ n₀ h₀ e
      exact hSW (by rw [hsg]; nofun) hinc1.2
  · -- incE
    by_cases et : t = 3
    · subst et
      have hp : p = .inc q' n h' := by rw [hXt] at hq'; exact hq'
      subst hp
      rcases hn'.to_inc with ⟨sh, c, hc⟩ | hc
      · -- `sl → inc`: the producer's post, the only one (`signals` reaches `waiters ≤ 1`)
        have hsz := hpost sh c q' n h' hc rfl
        obtain ⟨x, -, e⟩ := hSh.resolve_left fun e => by rw [e] at hsz; omega
        have hst := hI.step_push hpos e
        have hw0 : FCond.wOf x = FCond.wOf ((C Lo).lastS m) := by
          rw [hwx x e, hwl, hG 0 (by decide)]
        have hw1 : FCond.wOf x ≤ 1 := by rw [hwx x e]; split <;> omega
        have hE : Lo.WE.hist m' = Lo.WE.hist m := by
          rcases hEp' with e' | ⟨_, _, _, e', -⟩
          · exact e'
          · rw [hc] at e'; cases e'
        refine ⟨?_, ?_⟩
        · rw [hE]
          have h1 := FEvent.hist_pos hu.we
          have h2 := hu.ep2
          refine Classical.byContradiction fun hne => ?_
          have hsw := hu.epS (by omega)
          unfold FCond.Sated at hsw; unfold FCond.SStep at hst; omega
        · unfold FCond.Sated; rw [FCond.lastS_push e]; unfold FCond.SStep at hst; omega
      · -- `inc → inc`
        have hinc1 := hu.incE q' n h' hc
        have hE : Lo.WE.hist m' = Lo.WE.hist m := by
          rcases hEp' with e' | ⟨_, _, _, -, e'⟩
          · exact e'
          · cases e'
        rw [hE]
        exact ⟨hinc1.1, hSW (by rw [(hu.sig1 (u := 3) (by rw [hc]; rfl)).2]; nofun) hinc1.2⟩
    · rw [hG 3 (Ne.symm et)] at hq'
      have hinc1 := hu.incE q' n h' hq'
      have hsg : (G 3).2.ph = .sg := (hu.sig1 (u := 3) (by rw [hq']; rfl)).2
      have hE : Lo.WE.hist m' = Lo.WE.hist m := by
        rcases hEp' with e' | ⟨_, _, _, e', -⟩
        · exact e'
        · exact absurd (hu.sig1 (u := t) (by rw [e']; rfl)).1 et
      rw [hE]
      exact ⟨hinc1.1, hSW (by rw [hsg]; nofun) hinc1.2⟩
  · -- ent
    rw [(hph 3).1]; exact hu.ent (hcc 0 h0)
  · -- hold
    rw [(hph 3).1] at h1
    have hh := hu.hold h1
    by_cases e : t = 3
    · subst e
      by_cases hl : (L Lo).ph (G 3) = (G' 3).1.ph
      · rw [← hl]; exact hh
      · obtain ⟨h2, -⟩ := hlq hl
        rcases h2 with h2 | h2 <;> rw [show (L Lo).ph (G 3) = (G 3).1.ph from rfl, hh] at h2 <;>
          cases h2
    · rw [hG 3 (Ne.symm e)]; exact hh
  · -- reg
    -- `main`'s lock place after the step, when it held the mutex
    have hold0 : (G 0).1.ph = .holds → (G' 0).1.ph = .holds := fun h0 => by
      by_cases e : t = 0
      · subst e
        by_cases hl : (L Lo).ph (G 0) = (G' 0).1.ph
        · rw [← hl]; exact h0
        · obtain ⟨h2, -⟩ := hlq hl
          rcases h2 with h2 | h2 <;> rw [show (L Lo).ph (G 0) = (G 0).1.ph from rfl, h0] at h2 <;>
            cases h2
      · rw [hG 0 (Ne.symm e)]; exact h0
    -- a registration before the step, or `main`'s in this step (the new write)
    have hcase : ((C Lo).RegW m j ∧ ((C Lo).S.hist m')[j]! = ((C Lo).S.hist m)[j]!) ∨
        ∃ x : Word.Entry, x.clock = m'.clocks[t]! ∧ ((C Lo).S.hist m')[j]! = x ∧ t = 0 ∧
          ((G 0).2.c).crit = true := by
      rcases hSh with e | ⟨x, hx, e⟩
      · exact .inl ⟨(FCond.RegW.congr e).mp hj, by rw [e]⟩
      · rcases FCond.RegW.push e hj with hj' | ⟨rfl, hw0, hw1⟩
        · exact .inl ⟨hj', by rw [e, Word.get_push_lt hj'.2.1]⟩
        · have hr1 : ((G' 0).2.c).isReg = true := by
            rw [hwx x e] at hw1; revert hw1; cases ((G' 0).2.c).isReg <;> simp
          have hr0 : ((G 0).2.c).isReg = false := by
            rw [hwl] at hw0; revert hw0; cases ((G 0).2.c).isReg <;> simp
          exact .inr ⟨x, hx, by rw [e, Word.get_push_eq], henter hr1 hr0⟩
    rcases hcase with ⟨hj', e⟩ | ⟨x, hx, e, rfl, hcr⟩
    · rw [e, (hph 3).1]
      rcases hu.reg j hj' with h' | ⟨hlk, h' | h'⟩
      · exact .inl (VClock.le_trans h' (hclk 3))
      · exact .inr ⟨hlk, .inl ⟨hold0 h'.1, VClock.le_trans h'.2 (hclk 0)⟩⟩
      · exact .inr ⟨hlk, .inr (hbef _ h')⟩
    · -- `main` registered in this step: it holds the mutex, the producer is before its lock
      rw [e, hx]
      exact .inr ⟨by rw [(hph 3).1]; exact hu.ent hcr,
        .inl ⟨hold0 (hu.cinv.crit 0 hcr), VClock.le_refl _⟩⟩
  · -- w1
    cases hr : ((G 0).2.c).isReg
    · -- `main` registers in this step: the new state write is its registration
      rcases hSh with e | ⟨x, -, e⟩
      · have h1 := hwl'; rw [FCond.lastS_congr e, hwl, hr, h0] at h1; simp at h1
      · refine ⟨((C Lo).S.hist m).size,
          ⟨by omega, by rw [e, Array.size_push]; omega, ?_, ?_⟩, fun p hp1 hp2 => ?_⟩
        · rw [e, Word.get_push_lt (by omega), hwl, hr]; rfl
        · rw [e, Word.get_push_eq, hwx x e, h0]; rfl
        · rw [e, Array.size_push] at hp2
          obtain rfl : p = ((C Lo).S.hist m).size := by omega
          rw [e, Word.get_push_eq, hwx x e, h0]; rfl
    · obtain ⟨j, hj, hp⟩ := hu.w1 hr
      have hjs : j < ((C Lo).S.hist m).size := hj.2.1
      rcases hSh with e | ⟨x, -, e⟩
      · exact ⟨j, (FCond.RegW.congr e).mpr hj, by rw [e]; exact hp⟩
      · refine ⟨j, ⟨hj.1, by rw [e, Array.size_push]; omega, ?_, ?_⟩, fun p hp1 hp2 => ?_⟩
        · rw [e, Word.get_push_lt (by omega)]; exact hj.2.2.1
        · rw [e, Word.get_push_lt hj.2.1]; exact hj.2.2.2
        · rw [e, Array.size_push] at hp2
          by_cases hp3 : p < ((C Lo).S.hist m).size
          · rw [e, Word.get_push_lt hp3]; exact hp p hp1 hp3
          · obtain rfl : p = ((C Lo).S.hist m).size := by omega
            rw [e, Word.get_push_eq, hwx x e, h0]; rfl
  · -- snap: no registration while the producer is past its lock
    rw [(hph 3).2.2] at hn
    obtain ⟨hsg, hlt⟩ := hu.snap n hn
    refine ⟨by rw [(hph 3).1]; exact hsg, fun j hj => ?_⟩
    rcases hSh with e | ⟨x, -, e⟩
    · exact hlt j ((FCond.RegW.congr e).mp hj)
    · rcases FCond.RegW.push e hj with hj' | ⟨rfl, hw0, hw1⟩
      · exact hlt j hj'
      · have hr1 : ((G' 0).2.c).isReg = true := by
          rw [hwx x e] at hw1; revert hw1; cases ((G' 0).2.c).isReg <;> simp
        have hr0 : ((G 0).2.c).isReg = false := by
          rw [hwl] at hw0; revert hw0; cases ((G 0).2.c).isReg <;> simp
        have := hu.ent (henter hr1 hr0).2
        rw [hsg] at this; cases this
  · -- lvc: a registered `main` stays signalled (`signals = waiters` stays)
    rw [(hph 3).1] at h1
    have hw0 := hcw 0 h0
    have hsig := hu.lvc hw0 h1
    have hl : (G 3).2.ph ≠ .lk := fun hl => by rw [hl] at h1; cases h1
    have hnc : ((G' 0).2.c).crit = false := by
      cases hc : ((G' 0).2.c).crit
      · rfl
      · exact absurd (hu.ent (hcc 0 hc)) hl
    have hsw := hSW hl hsig.sated
    have hw1 : FCond.wOf ((C Lo).lastS m') = 1 := by rw [hwl', CPh.isReg_of_waits h0 hnc]; rfl
    unfold FCond.Sated at hsw
    exact hI.signalled_iff.mpr ⟨hw1, by omega⟩
  · -- est
    rw [(hph 0).1] at h1
    show ((Lo.WV.hist m')[(Lo.WV.hist m').size - 1]!).Val _; rw [hV]; exact hu.est h1
  · -- q
    rw [hkL, hkE, hkV]
    rcases hwt w hw with h' | rfl
    · exact hu.q w h'
    · exact .inr (.inl rfl)
  · -- xc
    by_cases e : u = t
    · subst e
      have hp' : p ≠ .out := by rw [hXt] at hu'; exact hu'
      rw [(hph u).1]
      by_cases hc : (G u).2.c = .out
      · rcases CPh.Next.of_out (hc ▸ hn') with h' | h'
        · exact absurd h' hp'
        · exact .inr (hinc h')
      · exact hu.xc u hc
    · rw [hG u e] at hu' ⊢; exact hu.xc u hu'

/-- **A step of the event's code keeps `U`** (`FLock.Fits.kstep` of `FEvent.prim`). -/
theorem estep (G : ThreadId → Gh) (rY : Res) (m m' : Mem) (t : ThreadId) (p : EPh) (q : LPh)
    (hlq : (((L Lo).ph (G t) = .out ∨ ((L Lo).ph (G t) = .away ∧ (E Lo).ph (G t) = .w1)) ∧
      (q = .out ∨ (q = .away ∧ p = .w1))) ∨ ((L Lo).ph (G t) = .gone ∧ q = .gone))
    (hu : U Lo G (rsum ((E Lo).W.cellsR m) rY) m) (hY : ∀ l, (E Lo).W.In l → rY.heap l = none)
    (hs : (E Lo).MStep ((E Lo).Resets t G) t m m')
    (hI : (E Lo).Inv (L Lo) (upd G t ((L Lo).set ((E Lo).set (G t) p) q rnil)) m') :
    U Lo (upd G t ((L Lo).set ((E Lo).set (G t) p) q rnil)) (rsum ((E Lo).W.cellsR m') rY) m' := by
  -- what the step does to the memory (`FEvent.MStep.*`)
  have hth := hs.threads
  have hclk := hs.clocks
  have hcells : ∀ l, ¬ Lo.WV.In l → m'.heap l = m.heap l := fun _ h => hs.cells h
  have hblk : Lo.st.BlkOk m → Lo.st.BlkOk m' := fun h => h.of_block fun _ _ hb => hs.block hb
  have hfp : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨ (e.block = Lo.b ∧ Lo.so ≤ e.off) := fun _ he =>
    (hs.fp he).imp_right (three_fp (.inr (.inr rfl)))
  have hbef : ∀ c, (L Lo).Before m c → (L Lo).Before m' c := fun _ ⟨i, l, hl, hc⟩ =>
    ⟨i, l, hs.lockLoc apV hl, hc⟩
  have hwt : ∀ w ∈ m'.waiters, w ∈ m.waiters ∨ w = (t, Lo.WV.key m) := fun _ hw => hs.waiters hw
  have hkV : Lo.WV.key m' = Lo.WV.key m := hs.key
  have hkE : Lo.WE.key m' = Lo.WE.key m := hu.we.key_of_addrs hs.addrs
  have hkL : (L Lo).key m' = (L Lo).key m :=
    let ⟨_, hb₀, _⟩ := hu.blk; (L Lo).key_of_addrs hs.addrs hb₀
  have hwd := fun W' (hW' : Three Lo W') (h : W'.Ok m Alive) =>
    hs.word h (fun h => h.1.elim) ((threeW (Lo := Lo)).word (V := Lo.WV) (.inr (.inr rfl)) hW')
  have hok3 := fun W' (hW' : Three Lo W') (h : W'.Ok m Alive) => (hwd W' hW' h).1
  have hhist := fun W' (hW' : Three Lo W') (h : W'.Ok m Alive) => (hwd W' hW' h).2
  have hG : ∀ u, u ≠ t → upd G t ((L Lo).set ((E Lo).set (G t) p) q rnil) u = G u :=
    fun u hu => upd_ne _ _ hu
  have hXt : (upd G t ((L Lo).set ((E Lo).set (G t) p) q rnil) t).2 = { (G t).2 with e := p } := by
    rw [upd_self]; rfl
  have hph : ∀ u, (upd G t ((L Lo).set ((E Lo).set (G t) p) q rnil) u).2.ph = (G u).2.ph ∧
      (upd G t ((L Lo).set ((E Lo).set (G t) p) q rnil) u).2.c = (G u).2.c := fun u => by
    by_cases e : u = t
    · subst e; rw [hXt]; exact ⟨rfl, rfl⟩
    · rw [hG u e]; exact ⟨rfl, rfl⟩
  have hsz : ∀ u, (upd G t ((L Lo).set ((E Lo).set (G t) p) q rnil) u).2.sz = (G u).2.sz :=
    fun u => by
      by_cases e : u = t
      · subst e; rw [hXt]
      · rw [hG u e]
  -- `t` is not `holds`
  have hnh : (G t).1.ph ≠ .holds := fun h => by
    rcases hlq with ⟨h' | ⟨h', -⟩, -⟩ | ⟨h', -⟩ <;>
      rw [show (L Lo).ph (G t) = (G t).1.ph from rfl, h] at h' <;> cases h'
  -- `t` in the condition's code is out of the event's, so not in its futex wait
  have hnaw : (G t).2.c ≠ .out → (L Lo).ph (G t) ≠ .away := fun hc ha => by
    rcases hlq with ⟨h' | ⟨-, hw⟩, -⟩ | ⟨h', -⟩
    · rw [ha] at h'; cases h'
    · have he : (G t).2.e = .out := hu.e_out hc
      rw [show (E Lo).ph (G t) = (G t).2.e from rfl, he] at hw; cases hw
    · rw [ha] at h'; cases h'
  -- a waiter of the event is the bystander, a setter `main`
  have hEt : (E Lo).ph (upd G t ((L Lo).set ((E Lo).set (G t) p) q rnil) t) = p := by
    rw [upd_self]; rfl
  have hwx : (p = .w0 ∨ p = .w1) → (G t).2.ph.isBy = true := fun hp => by
    have := hI.wx t (by rw [hEt]; exact hp)
    have h2 : (upd G t ((L Lo).set ((E Lo).set (G t) p) q rnil) t).2.ph.isBy = true := this
    rwa [(hph t).1] at h2
  have hsx : p.Setting → (G t).2.ph.setr = true := fun hp => by
    have := hI.sx t (by rw [hEt]; exact hp)
    have h2 : (upd G t ((L Lo).set ((E Lo).set (G t) p) q rnil) t).2.ph.setr = true := this
    rwa [(hph t).1] at h2
  -- a thread at the event's waiter places is out of the condition's code
  have hco : (p = .w0 ∨ p = .w1) → (G t).2.c = .out := fun hp => by
    by_cases hc : (G t).2.c = .out
    · exact hc
    · have h'' := hwx hp
      rcases hu.xc t hc with h' | h' <;> rw [h'] at h'' <;> cases h''
  have hS : Lo.WS.hist m' = Lo.WS.hist m := by
    rcases hhist _ (.inl rfl) hu.ws with e | ⟨e, -⟩
    · exact e
    · exact absurd e.symm ne_VS
  have hE : Lo.WE.hist m' = Lo.WE.hist m := by
    rcases hhist _ (.inr (.inl rfl)) hu.we with e | ⟨e, -⟩
    · exact e
    · exact absurd e.symm ne_VE
  -- a new waiter in the futex queue is `t` at the event, a waiter there
  have hnw : ∀ w ∈ m'.waiters, w ∈ m.waiters ∨ (w = (t, Lo.WV.key m) ∧ p = .w1) := fun w hw => by
    rcases hwt w hw with h' | rfl
    · exact .inl h'
    · have h1 := (hI.q _ hw hkV.symm).1
      rw [hEt] at h1; exact .inr ⟨rfl, h1⟩
  refine hu.congrHist (fun u => ⟨(hph u).1, (hph u).2, hsz u⟩) hS hE ?_
    ?_
    (StructLo.Rest.step (S := Lo.st) (fun _ => Lo.wv_box) hu.rest rfl hY fun l _ hw => hcells l hw)
    (hblk hu.blk) (hok3 _ (.inl rfl) hu.ws) (hok3 _ (.inr (.inl rfl)) hu.we)
    (hok3 _ (.inr (.inr rfl)) hu.wv) ?_ hI (fun h1 => ?_) (fun j hj => ?_) (fun h1 => ?_)
    (fun w hw => ?_)
  · -- shape
    refine Shape.congr hu.shape hth (fun u => (hph u).1) fun u hq' _ he => ?_
    by_cases e : u = t
    · subst e
      have hq' : (G u).2.ph.quiet = true := hq'
      have hp : p = .out := by
        cases p with
        | out => rfl
        | w0 => have h' := hwx (.inl rfl); revert h' hq'; cases (G u).2.ph <;> decide
        | w1 => have h' := hwx (.inr rfl); revert h' hq'; cases (G u).2.ph <;> decide
        | sw | sd =>
          have h' := hsx (by simp [EPh.Setting]); revert h' hq'; cases (G u).2.ph <;> decide
      show (upd G u _ u).2 = (G u).2
      rw [hXt, hp, ← he]
    · rw [hG u e]
  · -- g1
    by_cases e : t = 1
    · subst e
      rcases hlq with ⟨h' | ⟨h', -⟩, -⟩ | ⟨-, rfl⟩
      · rw [show (L Lo).ph (G 1) = .gone from hu.g1] at h'; cases h'
      · rw [show (L Lo).ph (G 1) = .gone from hu.g1] at h'; cases h'
      · rw [upd_self]; rfl
    · rw [hG 1 (Ne.symm e)]; exact hu.g1
  · -- the condition's invariant
    refine hu.cinv.other (t := t) rfl (fun hb => ?_)
      (fun hr ha => absurd ha (hnaw fun hc => by
        rw [show (C Lo).ph (G t) = (G t).2.c from rfl, hc] at hr; cases hr))
      (fun h' => h') hS hE hkE hkL (hs.waiters_at (key_EV Lo m) fun w hw hw2 w' hw' he hw'2 => by
        -- queued at the epoch: `main`, registered; at the event's word: at `w1`
        obtain ⟨_, _, _, hr, -⟩ := hu.cinv.q w hw hw2
        have h1 := (hu.einv.q w' hw' hw'2).1
        rw [he] at h1
        have hc : (G w.1).2.c ≠ .out := fun hc => by
          rw [show (C Lo).ph (G w.1) = (G w.1).2.c from rfl, hc] at hr; cases hr
        rw [show (E Lo).ph (G w.1) = (G w.1).2.e from rfl, hu.e_out hc] at h1; cases h1)
      (fun w hw _ => ?_)
      (fun u hr ha hw => by
        by_cases hut : u = t
        · rw [hut] at hr
          exact absurd (ha hut) (hnaw fun hc => by
            rw [show (C Lo).ph (G t) = (G t).2.c from rfl, hc] at hr; cases hr)
        · exact hs.woken_ne hut hw)
      (Nat.le_of_eq (by rw [hth])) hclk
    · -- `t` in the condition's busy code is a signaller out of the lock, not a waiter
      have hsig : ((G t).2.c).sig = true := by
        unfold CPh.busy at hb
        cases hc : ((G t).2.c).crit
        · rw [show (C Lo).ph (G t) = (G t).2.c from rfl, hc, Bool.false_or] at hb; exact hb
        · have := hu.cinv.crit t hc; exact absurd this hnh
      have hlp : (G t).1.ph = .out := (hu.cinv.lp t hsig).resolve_right hnh
      have hsg : (G t).2.ph = .sg := hu.cinv.sx t hsig
      rcases hlq with ⟨-, rfl | ⟨rfl, rfl⟩⟩ | ⟨hg', -⟩
      · show LPh.out = (G t).1.ph; rw [hlp]
      · have h' := hwx (.inr rfl); rw [hsg] at h'; cases h'
      · exact absurd (hlp.symm.trans hg') (by decide)
    · rcases hnw w hw with h' | ⟨rfl, hp⟩
      · exact .inl h'
      · refine .inr ⟨rfl, ?_⟩
        show ((G t).2.c).waits = false
        rw [hco (.inr hp)]; rfl
  · -- hold
    have hh := hu.hold h1
    by_cases e : t = 3
    · subst e; exact absurd hh hnh
    · rw [hG 3 (Ne.symm e)]; exact hh
  · -- reg
    rcases hu.reg j hj with h' | ⟨hlk, h' | h'⟩
    · exact .inl (VClock.le_trans h' (hclk 3))
    · refine .inr ⟨hlk, .inl ⟨?_, VClock.le_trans h'.2 (hclk 0)⟩⟩
      by_cases et : t = 0
      · subst et; exact absurd h'.1 hnh
      · rw [hG 0 (Ne.symm et)]; exact h'.1
    · exact .inr ⟨hlk, .inr (hbef _ h')⟩
  · -- est: the event stays set
    have hset := hu.est h1
    have hpos := FEvent.hist_pos hu.wv
    rcases hhist _ (.inr (.inr rfl)) hu.wv with e | ⟨-, x, e⟩
    · show ((Lo.WV.hist m')[(Lo.WV.hist m').size - 1]!).Val _; rw [e]; exact hset
    · refine hI.isSet_of (j := (Lo.WV.hist m).size - 1) ?_
        ((hI.round fun _ h => h).mono (Nat.zero_le _)) ?_
      · show _ < (Lo.WV.hist m').size; rw [e, Array.size_push]; omega
      · show ((Lo.WV.hist m')[(Lo.WV.hist m).size - 1]!).Val _
        rw [e, Word.get_push_lt (by omega)]; exact hset
  · -- q
    rw [hkL, hkE, hkV]
    rcases hwt w hw with h' | rfl
    · exact hu.q w h'
    · exact .inr (.inr rfl)

/-- `R` reads the producer's program place only. -/
theorem R_congr {Y Y' : ThreadId → X} (h : (Y' 3).ph = (Y 3).ph) : R Lo Y' = R Lo Y := by
  unfold R vOf; rw [h]

variable {kidOf : Tgt → Option (Bool × Ptr)}

/-- A same-memory change of the caller's part leaves this protocol's observations unchanged.
Its physical invariant does not constrain caller ghost fragments. -/
theorem U_part {G : ThreadId → Gh} {rX : Res} {m : Mem} {t : ThreadId} {r : Res}
    (hu : U Lo G rX m) (hi : (L Lo).Inv G rX m)
    (hi' : (L Lo).Inv (upd G t ((L Lo).setPart (G t) r)) rX m) :
    U Lo (upd G t ((L Lo).setPart (G t) r)) rX m := by
  obtain ⟨rY, hrX, hY⟩ := StructLo.Rest.split (S := Lo.st) (fun _ => Lo.ws_box) hu.rest
  subst rX
  exact U_own_native (.inl rfl) hu hi hY (FStepIn.refl _ _) (fun _ _ => rfl) hi' rfl rfl

/-- **A step on a thread's own part keeps `U`** (`FLock.PartStep`, `Fits.pstep`): the native
framed invariant transport, at the rest with the state word's new cells (`PartStep.word`). -/
theorem partStable (t : ThreadId) (G : ThreadId → Gh) (rX : Res) (m : Mem)
    (G' : ThreadId → Gh) (m' : Mem) (hs : (L Lo).PartStep t G rX m G' m') (hu : U Lo G rX m) :
    ∃ rX', Res.Sim rX' rX ∧ U Lo G' rX' m' := by
  obtain ⟨rY, hrX, hY⟩ := StructLo.Rest.split (S := Lo.st) (fun _ => Lo.ws_box) hu.rest
  subst hrX
  obtain ⟨r, -, -, hi, hfs, rfl, hcW, -, -, hi', hsim⟩ := hs.word hu.ws
  exact ⟨_, hsim, U_own_native (.inl rfl) hu hi hY hfs.cells hcW hi' rfl rfl⟩

/-- **The protocol has the lock**, for the threads that run its code (`ok`). -/
theorem fitsL : (L Lo).Fits (FPrim.empty Gh) (proto Lo kidOf) (U Lo) ok :=
  .ofLock (fun _ _ => Iff.rfl) (fun _ h => h.1) (fun _ h => h.1) (fun _ _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) stable (fun _ _ _ t _ hu => atStop t hu) partStable
    (.of_R fun _ => .sep (.up _) (.up _))

instance : (proto Lo kidOf).ErrnoStable := fitsL.errnoStable

/-- **The protocol has the condition** (the lock's laws as for `fitsL`); the window: the epoch
has at most two writes (`ep2`). -/
theorem fitsC : (C Lo).Fits (L Lo) (proto Lo kidOf) (U Lo) ok where
  win _ _ m hu _ _ _ _ _ _ _ := by
    have : ((C Lo).Ep.hist m).size ≤ 2 := hu.ep2
    omega
  toFits := { fitsL with
  kfin _ h := h.2.2.1
  kjoins g h := h.2.2.1
  sub _ _ _ hu := ⟨hu.cinv, fun W hW => by
    rcases hW with rfl | rfl
    · exact ⟨hu.ws.anti fun _ => hu.alive_c,
        StructLo.Rest.split (S := Lo.st) (fun _ => Lo.ws_box) hu.rest⟩
    · exact ⟨hu.we.anti fun _ => hu.alive_c,
        StructLo.Rest.split (S := Lo.st) (fun _ => Lo.we_box) hu.rest⟩⟩
  apart W hW := by rcases hW with rfl | rfl <;> first | exact apS | exact apE
  lph _ _ := rfl
  lpart _ _ := rfl
  lheld _ _ := rfl
  lR G t p r hr := by
    change R Lo (fun u => (upd G t ((C Lo).set (G t) p) u).2) r
    rw [R_congr (Y := fun u => (G u).2) (by
      show (upd G t ((C Lo).set (G t) p) 3).2.ph = (G 3).2.ph
      by_cases e : t = 3
      · subst e; rw [upd_self]; rfl
      · rw [upd_ne _ _ (Ne.symm e)])]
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
    rcases hs with ⟨W, rY, hW, rfl, rfl, hY, hI,
      ⟨p, q, h, ⟨hn | ⟨⟨⟩, -⟩, hq, hs, hEp, hsg, -⟩, -, rfl⟩ | ⟨r, -, hi, -, hs, hcW, -, -, hL, rfl⟩⟩
    · refine cstep G rY m m' t p q h W hW hn hq hu hY hs hEp (fun sh c q n h' e1 e2 => ?_) hI
      rw [e1, e2] at hsg
      obtain ⟨-, x, e⟩ := hsg
      rw [e, Array.size_push]
    · exact U_own_native (hW.imp id .inl) hu hi hY hs.cells hcW hL rfl rfl }

/-- **The protocol has the event** (the lock's laws as for `fitsL`). -/
theorem fitsE : (L Lo).Fits ((E Lo).prim (L Lo)) (proto Lo kidOf) (U Lo) ok := { fitsL with
  kfin _ h := h.2.2.2.1
  kjoins g h := h.2.2.2
  sub _ _ _ hu := ⟨hu.einv, fun _ hW => hW ▸ ⟨hu.wv.anti fun _ => hu.alive_e, StructLo.Rest.split (S := Lo.st) (fun _ => Lo.wv_box) hu.rest⟩⟩
  apart _ hW := hW ▸ apV
  lph _ _ := rfl
  lpart _ _ := rfl
  lheld _ _ := rfl
  lR G t p r hr := by
    change R Lo (fun u => (upd G t ((E Lo).set (G t) p) u).2) r
    rw [R_congr (Y := fun u => (G u).2) (by
      show (upd G t ((E Lo).set (G t) p) 3).2.ph = (G 3).2.ph
      by_cases e : t = 3
      · subst e; rw [upd_self]; rfl
      · rw [upd_ne _ _ (Ne.symm e)])]
    exact hr
  ph_l _ _ _ := rfl
  set_l _ _ _ _ := rfl
  ph_part _ _ := rfl
  set_part _ _ _ := rfl
  role_l _ _ _ _ := Iff.rfl
  role_part _ _ _ := Iff.rfl
  ok_calm _ _ _ h := h.elim
  kstep := by
    intro t G rX m G' rX' m' hs hu
    rcases hs with ⟨W, rY, rfl, rfl, rfl, hY, hI,
      ⟨p, q, h, ⟨hlq, rfl, hs, -⟩, -, rfl⟩ | ⟨r, -, hi, -, hs, hcW, -, -, hL, rfl⟩⟩
    · exact estep G rY m m' t p q hlq hu hY hs hI
    · exact U_own_native (.inr (.inr rfl)) hu hi hY hs.cells hcW hL rfl rfl }

end Late
end Zig
