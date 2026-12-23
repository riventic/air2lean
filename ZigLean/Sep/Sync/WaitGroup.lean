import ZigLean.Sep.Sync.Event
import ZigLean.Sep.Sync.WordNewest

/-!
# The wait group, over full-state resources

A wait group (`Thread.WaitGroup` of 0.14.1 and 0.15.2) is a `usize` state word (`2 ·` the pending
finishes `+ 1` once a thread waits) and, 8 bytes behind it, a futex event
(`ZigLean/Sep/Sync/Event.lean`). `startMany(n)` adds `2n` (relaxed); `finish` subtracts 2
(acq-rel) and sets the event if it read 3, the last pending finish with a waiter; `wait` adds 1
(acquire) and waits at the event if a finish is pending. This module is the component once for
every protocol that has such a group (`FGroup`, its invariant `FGroup.Inv`, the protocol
`FGroup.Fits`), and the contract of its code (`WaitGroupImpl`). An implementation walks its code
with the rules here and those of its event (`EventImpl`).

- **The group** (`FGroup E`): the state word `S`, the live set `Lv` of the threads that may still
  access it, and three functions of the ghost values that the protocol chooses: the pending
  finishes `pn`, whether a thread waits `wa`, and the clocks `fc` that finishes recorded.
- **The roles** are the event's: `E.wx` is the waiter that read a pending finish, `E.sx` the
  thread whose finish read 3, until its set.
- **The invariant** (`FGroup.Inv`): the word's newest write is `2 · pn + wa`; its release clock is
  above every recorded finish; an `is_set` write exists only when nothing is pending, above every
  recorded finish, and at most once; with a waiter and nothing pending the event is set or its
  setter is on its way (no lost wakeup).
- **The waiter's return** (`FGroup.Done`): nothing is pending, every recorded finish happened
  before the waiter's next step, and so did the setter's write of the event. The protocol records
  the finisher's clock in `fc`, so the waiter sees what each finisher wrote before its finish.
- **Any number of threads** may start and finish, and any number of finishes may be pending
  (below `2 ^ 63 - 1`, std's assertion).

**Scope.** One waiter: std's `wait` asserts that no other thread waits, and `EventImpl` has one
waiter at a time. `reset` and `isDone` are not in the contract (`EventImpl` has no `reset`), so a
group is waited on once. The state word is 64 bits wide, as in every supported target.
-/

namespace Zig

open Conc Proto

/-- **A wait group** next to its event `E` (module doc). -/
structure FGroup {γ : Type} (E : FEvent γ) where
  S : Word 64 8
  /-- The event is 8 bytes behind the state, in one block. -/
  ptr_e : E.W.ptr = S.ptr.add 8
  /-- The threads that may still access the state word (`Word.Ok`). -/
  Lv : γ → Prop
  /-- The pending finishes. -/
  pn : (ThreadId → γ) → Nat
  /-- A thread waits (it did its `add(1)`). -/
  wa : (ThreadId → γ) → Bool
  /-- The clocks of finishes that a thread's ghost value records. -/
  fc : γ → VClock → Prop

namespace FGroup

variable {γ : Type} {E : FEvent γ} (W : FGroup E)

/-- The newest write of the state word. -/
abbrev newest (m : Mem) : Word.Entry := (W.S.hist m)[(W.S.hist m).size - 1]!

/-- The group's invariant (module doc). -/
structure Inv (L : FLock γ) (G : ThreadId → γ) (m : Mem) : Prop where
  /-- The state word is `2 · pn + wa`, without a wrap. -/
  gv : (W.newest m).Val (BitVec.ofNat 64 (2 * W.pn G + (W.wa G).toNat))
  room : 2 * W.pn G + 1 < 2 ^ 64
  /-- The state's release clock is above every recorded finish. -/
  gw : ∀ u c, W.fc (G u) c → VClock.le c (W.newest m).relClock = true
  /-- The waiter did its `add(1)`, and it is one thread. -/
  wx : ∀ u, E.wx (G u) → W.wa G = true
  wx1 : ∀ u v, E.wx (G u) → E.wx (G v) → u = v
  /-- An `is_set` write: nothing is pending, a thread waits, and the write is above every recorded
  finish. -/
  set : ∀ j < (E.W.hist m).size, (E.W.hist m)[j]!.Val (2 : BitVec 32) →
    W.pn G = 0 ∧ W.wa G = true ∧
      ∀ u c, W.fc (G u) c → VClock.le c (E.W.hist m)[j]!.clock = true
  /-- There is at most one. -/
  one : ∀ i < (E.W.hist m).size, ∀ j < (E.W.hist m).size,
    (E.W.hist m)[i]!.Val (2 : BitVec 32) → (E.W.hist m)[j]!.Val (2 : BitVec 32) → i = j
  /-- No lost wakeup: with a waiter and nothing pending the event is set, or its setter runs. -/
  last : ∀ u, E.wx (G u) → W.pn G = 0 → E.IsSet m ∨ ∃ v, v < m.threads.size ∧ E.sx (G v) ∧
    (L.ph (G v) = .out ∨ L.ph (G v) = .gone)

/-- **What the waiter `t` knows when its `wait` returns** (module doc); if it waited at the event
(`E.wx`), the event is set. -/
def Done (t : ThreadId) (G : ThreadId → γ) (m : Mem) : Prop :=
  W.pn G = 0 ∧ (∀ u c, W.fc (G u) c → VClock.le c (m.clocks[t]!) = true) ∧
    (∀ j < (E.W.hist m).size, (E.W.hist m)[j]!.Val (2 : BitVec 32) →
      VClock.le (E.W.hist m)[j]!.clock (m.clocks[t]!) = true) ∧ (E.wx (G t) → E.IsSet m)

/-- **An RMW of the state word by `t`**, as the protocol sees it: it read the newest write `old`,
its own write is the newest and continues the release sequence, and it changes nothing else (the
facts of `FLock.wp_wordRmw`). The lock's invariant after it is at the ghost values before it. -/
def Rmw (L : FLock γ) (t : ThreadId) (op : RmwOp) (ord : AtomicOrder) (v old : BitVec 64)
    (G : ThreadId → γ) (rY : Res) (m m' : Mem) : Prop :=
  m.current = t ∧ (∀ l, W.S.In l → rY.heap l = none) ∧ (W.newest m).Val old ∧
  W.S.Holds m' (op.apply false old v) ∧
  W.S.hist m' = (W.S.hist m).push (Word.rmwEnt m' t ord (W.newest m) (op.apply false old v)) ∧
  (ord.isAcq = true → VClock.le (W.newest m).relClock (m'.clocks[t]!) = true) ∧
  W.S.Ok m' (fun u => W.Lv (G u)) ∧
  (∀ hF : Heap, (∀ x, W.S.o ≤ x → x < W.S.o + 8 → hF (W.S.b, x) = none) → FStepIn hF m m') ∧
  E.W.hist m' = E.W.hist m ∧
  L.Inv G (rsum (W.S.cellsR m') rY) m'

/-- **A protocol that keeps the group** next to a lock `L`: it has the event (`FEvent.prim`), the
state word's cells and the group's invariant, and a thread that still has to set the event has not
ended and does not join. -/
structure Fits (L : FLock γ) {Tgt : Type} (P : Proto Tgt γ)
    (U : (ThreadId → γ) → Res → Mem → Prop) (ok : γ → Prop) : Prop
    extends L.Fits (E.prim L) P U ok where
  rest : W.S.InRest U W.Lv
  apL : W.S.ApartL L.toLockWord
  ginv : ∀ G rX m, U G rX m → W.Inv L G m
  fin_sx : ∀ g, P.fin g → ¬ E.sx g
  joins_sx : ∀ g, P.joins g → ¬ E.sx g

variable {W} {L : FLock γ} {Tgt : Type} {P : Proto Tgt γ}
  {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop} {t : ThreadId} {g : γ}

/-! ## The state's value -/

/-- What the state word holds. -/
theorem Inv.old_toNat {G : ThreadId → γ} {m : Mem} (hI : W.Inv L G m) {old : BitVec 64}
    (hv : (W.newest m).Val old) : old.toNat = 2 * W.pn G + (W.wa G).toNat := by
  have hr := hI.room
  have hb : (W.wa G).toNat ≤ 1 := Bool.toNat_le _
  rw [Word.Entry.val_inj hv hI.gv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- The word that was written is the newest write's value. -/
theorem Rmw.val {op : RmwOp} {ord : AtomicOrder} {v old : BitVec 64} {G : ThreadId → γ} {rY : Res}
    {m m' : Mem} (h : W.Rmw L t op ord v old G rY m m') :
    (W.newest m').Val (op.apply false old v) := by
  obtain ⟨-, -, -, -, hh, -⟩ := h
  unfold newest
  rw [hh, Array.size_push, Nat.add_sub_cancel, Word.get_push_eq]
  exact intOfBytes_rmw _

theorem Fits.invG (hW : W.Fits L P U ok) {G : ThreadId → γ} {m : Mem} (hi : P.inv G m) :
    W.Inv L G m := by
  obtain ⟨rX, -, hU⟩ := (hW.inv G m).mp hi
  exact hW.ginv G rX m hU

/-- The event's pointer, from the state's (`&self.event`). -/
theorem Fits.proj (hW : W.Fits L P U ok) {G : ThreadId → γ} {m : Mem} (hi : P.inv G m) :
    (ptrProject W.S.ptr (·.add 8)).run m = pure (W.S.ptr.add 8, m) := by
  obtain ⟨rX, -, hU⟩ := (hW.inv G m).mp hi
  obtain ⟨blk, hb, -, hs, -⟩ := (hW.rest G rX m hU).1.blk
  refine ptrProject_block_run hb rfl (Int.natCast_nonneg _) ?_
  simp only [Word.ptr]; omega

/-! ## The state's RMWs -/

/-- **An RMW of the group's state** by `t` at `g`, a thread that may access it (`Lv`). -/
theorem Fits.wp_rmw (hW : W.Fits L P U ok) (hcost : P.cost = none) {σ : Type} {s : σ}
    {op : RmwOp} {ord : AtomicOrder} {v : BitVec 64} {p : Ptr} (hp : p = W.S.ptr)
    {G : ThreadId → γ} {m : Mem} {n : Nat} (hlv : W.Lv g) (hi : P.inv (upd G t g) m)
    {Q : BitVec 64 × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ rY m₁ m' old, G₁ t = g → m'.current = t →
      L.Inv G₁ (rsum (W.S.cellsR m₁) rY) m₁ → U G₁ (rsum (W.S.cellsR m₁) rY) m₁ →
      old.toNat = 2 * W.pn G₁ + (W.wa G₁).toNat → W.Rmw L t op ord v old G₁ rY m₁ m' →
      Q (old, s) G₁ m' k) :
    P.WP t ((atomicRmwC op false ord 8 p v : CM Tgt σ (BitVec 64)).run s) Q G m n := by
  subst hp
  refine FLock.wp_wordRmw hW.toFits hW.rest hW.apL hi
    (fun k hk G₁ rY m₁ m' old hg₁ hc₁ hU hL₁ hY hv hH hh hacq hw' hw hcl ⟨c, hr⟩ hA _ _ hL => ?_)
    hcost hlv
  have hI := hW.ginv G₁ _ m₁ hU
  have hE := (hW.sub G₁ _ m₁ hU).2 E.W rfl
  have hap : W.S.b ≠ E.W.b ∨ W.S.o + 8 ≤ E.W.o ∨ E.W.o + 4 ≤ W.S.o := by
    have he := W.ptr_e
    simp only [Word.ptr, Ptr.add, Ptr.mk.injEq] at he
    exact .inr (.inl (by omega))
  have hhE := (Word.preserve_apart (W := W.S) hE.1 hA
    (fun l hl => (Word.atomicRmw_rest hw (hc₁ ▸ hcl) hr).heap l hl) hap).2
  exact h k hk G₁ rY m₁ m' old hg₁ ((hA (fun _ => none) (fun _ _ _ => rfl)).current.trans hc₁)
    hL₁ hU (hI.old_toNat hv) ⟨hc₁, hY, hv, hH, hh, hacq, hw', hA, hhE, hL⟩

/-- std's assertions on the pending count `old / 2`. -/
theorem lt_half {v : BitVec 64} (h : v.toNat / 2 < 2 ^ 63 - 1) :
    Zig.lt false (v / 2) (9223372036854775807 : BitVec 64) = true := by
  simp only [Zig.lt, Bool.false_eq_true, ↓reduceIte, BitVec.ult, BitVec.toNat_udiv, decide_eq_true_eq]
  exact h

theorem gt_half {v : BitVec 64} (h : 0 < v.toNat / 2) :
    Zig.gt false (v / 2) (0 : BitVec 64) = true := by
  simp only [Zig.gt, Zig.lt, Bool.false_eq_true, ↓reduceIte, BitVec.ult, BitVec.toNat_udiv,
    decide_eq_true_eq]
  exact h

/-- The protocol at a stop of `t`, as a thread's place in the ghost values. -/
theorem Fits.at (hW : W.Fits L P U ok) {G : ThreadId → γ} {rX : Res} {m : Mem} (hg : G t = g)
    (hL : L.Inv G rX m) (hU : U G rX m) : P.inv (upd G t g) m := by
  rw [← hg, upd_same]; exact (hW.inv G m).mpr ⟨rX, hL, hU⟩

/-- **`startMany`'s `add(2n)`** (relaxed), with room for the finishes: std's assertion holds. -/
theorem Fits.wp_start (hW : W.Fits L P U ok) (hcost : P.cost = none) {σ : Type} {s : σ}
    {gx : γ} {n : BitVec 64} (hlv : W.Lv g)
    (hroom : ∀ G m, P.inv (upd G t g) m → W.pn (upd G t g) + n.toNat < 2 ^ 63 - 1)
    (hstep : ∀ G rY m m' old, G t = g → U G (rsum (W.S.cellsR m) rY) m →
      W.Rmw L t .add .relaxed (2 * n) old G rY m m' → P.inv (upd G t gx) m')
    {G : ThreadId → γ} {m : Mem} {d : Nat} (hi : P.inv (upd G t g) m)
    {Q : BitVec 64 × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, d = k + 1 → ∀ G₁ m' (old : BitVec 64), m'.current = t →
      Zig.lt false (old / 2) (9223372036854775807 : BitVec 64) = true →
      P.inv (upd G₁ t gx) m' → Q (old, s) G₁ m' k) :
    P.WP t ((atomicRmwC .add false .relaxed 8 W.S.ptr (2 * n) : CM Tgt σ (BitVec 64)).run s)
      Q G m d := by
  refine hW.wp_rmw hcost rfl hlv hi fun k hk G₁ rY m₁ m' old hg hc hL hU ho hr => ?_
  have hn := hroom G₁ m₁ (hW.at hg hL hU)
  rw [← hg, upd_same] at hn
  have := Bool.toNat_le (W.wa G₁)
  exact h k hk G₁ m' old hc (lt_half (by omega)) (hstep G₁ rY m₁ m' old hg hU hr)

/-- **`finish`'s `sub(2)`** (acq-rel) with a finish pending: std's assertion holds, and the thread
has the setter's role iff it read 3. -/
theorem Fits.wp_fin (hW : W.Fits L P U ok) (hcost : P.cost = none) {σ : Type} {s : σ}
    {gx : VClock → Bool → γ} (hlv : W.Lv g)
    (hpn : ∀ G m, P.inv (upd G t g) m → 0 < W.pn (upd G t g))
    (hstep : ∀ G rY m m' old b, G t = g → U G (rsum (W.S.cellsR m) rY) m →
      W.Rmw L t .sub .acqRel 2 old G rY m m' → (b = true ↔ old = 3) →
      P.inv (upd G t (gx (m'.clocks[t]!) b)) m')
    {G : ThreadId → γ} {m : Mem} {d : Nat} (hi : P.inv (upd G t g) m)
    {Q : BitVec 64 × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, d = k + 1 → ∀ G₁ m' (old : BitVec 64) c, m'.current = t →
      Zig.gt false (old / 2) (0 : BitVec 64) = true →
      (old = 3 ∧ P.inv (upd G₁ t (gx c true)) m') ∨
        (old ≠ 3 ∧ P.inv (upd G₁ t (gx c false)) m') → Q (old, s) G₁ m' k) :
    P.WP t ((atomicRmwC .sub false .acqRel 8 W.S.ptr 2 : CM Tgt σ (BitVec 64)).run s) Q G m d := by
  refine hW.wp_rmw hcost rfl hlv hi fun k hk G₁ rY m₁ m' old hg hc hL hU ho hr => ?_
  have hn := hpn G₁ m₁ (hW.at hg hL hU)
  rw [← hg, upd_same] at hn
  refine h k hk G₁ m' old (m'.clocks[t]!) hc (gt_half (by omega)) ?_
  by_cases e : old = 3
  · exact .inl ⟨e, hstep G₁ rY m₁ m' old true hg hU hr (iff_of_true rfl e)⟩
  · exact .inr ⟨e, hstep G₁ rY m₁ m' old false hg hU hr (iff_of_false (by decide) e)⟩

/-! ## The waiter -/

/-- The event's premises at the waiter's entry (`EventImpl.wait_wp`): it is the only one, and each
`waiting` write is its own. -/
theorem Fits.entry (hW : W.Fits L P U ok) {G : ThreadId → γ} {m : Mem} (hwx : E.wx g)
    (hi : P.inv (upd G t g) m) :
    (∀ u, u ≠ t → ¬ (E.ph (G u)).Waiting) ∧
    ∀ j < (E.W.hist m).size, (E.W.hist m)[j]!.Val (1 : BitVec 32) →
      VClock.le (E.W.hist m)[j]!.clock (m.clocks[t]!) = true := by
  obtain ⟨rX, -, hU⟩ := (hW.inv _ m).mp hi
  have hI := hW.ginv _ rX m hU
  have hE := (hW.sub _ rX m hU).1
  have hwt : E.wx (upd G t g t) := by rw [upd_self]; exact hwx
  refine ⟨fun u hu hw => hu (hI.wx1 u t (hE.wx u ?_) hwt), fun j hj hv => ?_⟩
  · rw [upd_ne _ _ hu]; exact hw
  · obtain ⟨u, hu, hc⟩ := hE.wby j hj hv
    rwa [hI.wx1 u t hu hwt] at hc

/-- **The waiter's sleep is no deadlock** if the protocol shows it while a finish is pending: with
none pending, the thread whose finish read 3 is about to set the event. -/
theorem Fits.live (hW : W.Fits L P U ok) {G : ThreadId → γ} {m : Mem} (ht : E.ph (G t) = .w1)
    (hi : P.inv G m) (hs : ¬ E.IsSet m) (hl : 0 < W.pn G → P.Live t G m) : P.Live t G m := by
  rcases Nat.eq_zero_or_pos (W.pn G) with h0 | h0
  · obtain ⟨rX, hL, hU⟩ := (hW.inv G m).mp hi
    have hE := (hW.sub G rX m hU).1
    obtain ⟨v, hv, hsx, hlv⟩ :=
      ((hW.ginv G rX m hU).last t (hE.wx t (.inr ht)) h0).resolve_left hs
    intro _ hall
    rcases hall v hv with h | h | h
    · exact hW.fin_sx _ h hsx
    · have := hL.w.notQ (t := v) (by rcases hlv with e | e <;> simp only [FLock.pl, e] <;> decide)
        (by rcases hlv with e | e <;> simp only [FLock.pl, e] <;> decide)
        (by rcases hlv with e | e <;> simp only [FLock.pl, e] <;> decide)
      rw [this] at h; cases h
    · exact hW.joins_sx _ h hsx
  · exact hl h0

/-- **After the event's wait**: the waiter synchronized with the one set. -/
theorem Fits.done_set (hW : W.Fits L P U ok) {G : ThreadId → γ} {m : Mem} (hi : P.inv G m)
    (hs : E.IsSet m) (hy : E.Synced t m) : W.Done t G m := by
  obtain ⟨rX, -, hU⟩ := (hW.inv G m).mp hi
  have hI := hW.ginv G rX m hU
  have hE := hW.sub G rX m hU
  have hpos := FEvent.hist_pos (hE.2 E.W rfl).1
  have hle : ∀ j < (E.W.hist m).size, (E.W.hist m)[j]!.Val (2 : BitVec 32) →
      VClock.le (E.W.hist m)[j]!.clock (m.clocks[t]!) = true := fun j hj hv =>
    hE.1.synced_first hy hj hv fun i hij hv' => by
      have := hI.one i (by omega) j hj hv' hv; omega
  obtain ⟨h0, -, hc⟩ := hI.set _ (by omega) hs
  exact ⟨h0, fun u c h => VClock.le_trans (hc u c h) (hle _ (by omega) hs), hle, fun _ => hs⟩

/-- **After an `add(1)` that read 0**: nothing was pending, no thread set the event, and the
acquire read every recorded finish; the thread does not take the waiter's role. -/
theorem Fits.done_add (hW : W.Fits L P U ok) {G : ThreadId → γ} {rY : Res} {m m' : Mem}
    {old : BitVec 64} {g' : γ} (hI : W.Inv L G m) (h0 : W.pn G = 0) (hw : W.wa G = false)
    (hr : W.Rmw L t .add .acquire 1 old G rY m m')
    (hfc : ∀ c, W.fc g' c → W.fc (G t) c) (hnw : ¬ E.wx g') (hi : P.inv (upd G t g') m') :
    W.Done t (upd G t g') m' := by
  have ho := hI.old_toNat hr.2.2.1
  have hI' := hW.invG hi
  have hn := hI'.old_toNat hr.val
  obtain ⟨-, -, -, -, -, hacq, -, -, hhE, -⟩ := hr
  have ho0 : old = 0 := BitVec.eq_of_toNat_eq (by rw [ho, h0, hw]; rfl)
  subst ho0
  refine ⟨?_, fun u c h => VClock.le_trans (hI.gw u c ?_) (hacq rfl), fun j hj hv => ?_,
    fun h => absurd (by rwa [upd_self] at h) hnw⟩
  · have h1 : (RmwOp.apply .add false (0 : BitVec 64) 1).toNat = 1 := by decide
    rw [h1] at hn; have := Bool.toNat_le (W.wa (upd G t g')); omega
  · by_cases e : u = t
    · subst e; rw [upd_self] at h; exact hfc c h
    · rwa [upd_ne _ _ e] at h
  · rw [hhE] at hj hv
    rw [(hI.set j hj hv).2.1] at hw; cases hw

/-- **`wait`'s `add(1)`** (acquire) with no thread waiting: std's assertion holds (the state is
even); the thread takes the waiter's role iff a finish is pending, else it is done. -/
theorem Fits.wp_waitAdd (hW : W.Fits L P U ok) (hcost : P.cost = none) {σ : Type} {s : σ}
    {gx : Bool → γ} (hlv : W.Lv g) (hnw : ¬ E.wx (gx false))
    (hfc : ∀ c, W.fc (gx false) c → W.fc g c)
    (hwa : ∀ G m, P.inv (upd G t g) m → W.wa (upd G t g) = false)
    (hstep : ∀ G rY m m' old b, G t = g → U G (rsum (W.S.cellsR m) rY) m →
      W.Rmw L t .add .acquire 1 old G rY m m' → (b = true ↔ 0 < W.pn G) →
      P.inv (upd G t (gx b)) m')
    {G : ThreadId → γ} {m : Mem} {d : Nat} (hi : P.inv (upd G t g) m)
    {Q : BitVec 64 × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, d = k + 1 → ∀ G₁ m' (old : BitVec 64), m'.current = t → old &&& 1 = 0 →
      (Zig.gt false (old / 2) (0 : BitVec 64) = true ∧ P.inv (upd G₁ t (gx true)) m') ∨
        (old = 0 ∧ W.Done t (upd G₁ t (gx false)) m' ∧ P.inv (upd G₁ t (gx false)) m') →
      Q (old, s) G₁ m' k) :
    P.WP t ((atomicRmwC .add false .acquire 8 W.S.ptr 1 : CM Tgt σ (BitVec 64)).run s) Q G m d := by
  refine hW.wp_rmw hcost rfl hlv hi fun k hk G₁ rY m₁ m' old hg hc hL hU ho hr => ?_
  have hw := hwa G₁ m₁ (hW.at hg hL hU)
  rw [← hg, upd_same] at hw
  rw [hw, Bool.toNat_false, Nat.add_zero] at ho
  have hev : old &&& 1 = 0 := by
    refine BitVec.eq_of_toNat_eq ?_
    rw [BitVec.toNat_and, show (1 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod, ho]
    simp
  refine h k hk G₁ m' old hc hev ?_
  rcases Nat.eq_zero_or_pos (W.pn G₁) with h0 | h0
  · have hi' := hstep G₁ rY m₁ m' old false hg hU hr (iff_of_false (by decide) (by omega))
    exact .inr ⟨BitVec.eq_of_toNat_eq (by rw [ho, h0]; rfl),
      hW.done_add (hW.ginv G₁ _ m₁ hU) h0 hw hr (by rw [hg]; exact hfc) hnw hi', hi'⟩
  · exact .inl ⟨gt_half (by omega), hstep G₁ rY m₁ m' old true hg hU hr (iff_of_true rfl h0)⟩

end FGroup

/-- **A wait-group implementation** in generated code: `startMany(wg, n)`, `finish(wg)` and
`wait(wg)` with the rules that a client uses, for every protocol that keeps the group next to a
lock (`W.Fits L P U ok`) and counts no turns. The group is at `W.S.ptr`, its event 8 bytes behind.

- `startMany_wp`: the thread goes from `g` to `gx`. The protocol keeps room for `n` more finishes
  (std's assertion), and its invariant holds after the `add(2n)` (`hstep`).
- `finish_wp_resource`: a finish is pending (`hpn`: a finish without a start has no rule). The
  thread goes to `gx c b` with the clock `c` of its `sub(2)`, `b` iff it read 3; the protocol's
  invariant holds after it (`hstep`). A thread that read 3 has the setter's role (`E.sx`) and sets
  the event; it returns at the event's `sd`, the event set. The finisher is out of the lock's code
  or left it for good (`gone`, premise THR-12: `FEvent.GoneUnjoined`).
- `wait_wp_resource`: no thread waited before (`hwa`, std's assertion). The thread goes to `gx b`,
  `b` iff a finish was pending; then it has the waiter's role (`E.wx`) and waits at the event. The
  protocol shows that its sleep while a finish is pending is no deadlock (`hlive`); with none
  pending the group shows it (`FGroup.Fits.live`). It returns with `FGroup.Done`: nothing pending,
  and every recorded finish and the event's set happened before its next step. So a `wait` that
  returns early has no instance.

`startMany`'s `hstep`, `finish`'s and `wait`'s get the RMW's facts (`FGroup.Rmw`) and the rest
before it. Their invariant after it includes the group's (`FGroup.Fits.ginv`): the count, the
clocks and the roles that `Inv` ties to the state word.

**Limits.** One waiter, once: `reset` and `isDone` are not in the contract (module doc).

The caller parts follow the event's (`EventImpl`): a Plain caller admits `wait` and keeps its part,
a positive unmetered fragment admits `finish` and keeps it; `wait_wp` and `finish_wp` are
derived. -/
structure WaitGroupImpl (Tgt : Type) where
  startMany : Ptr → BitVec 64 → ConcM Tgt Unit
  finish : Ptr → ConcM Tgt Unit
  wait : Ptr → ConcM Tgt Unit
  /-- What the memory must hold for this code to run: its event's environment (`LockRules`, "The
  environment of an implementation"; no function takes an `Io` value). -/
  env : FAssn := FAssn.emp
  env_persistent : Persistent env := by exact Persistent.emp
  finish_pre : ThreadId → FAssn
  finish_post : ThreadId → Res → FAssn
  finish_unmetered_pre : ∀ (t : ThreadId) (r : Res), 0 < r.gh.ac.frag .unmetered → finish_pre t r
  finish_unmetered_post : ∀ (t : ThreadId) (r r' : Res), 0 < r.gh.ac.frag .unmetered →
    finish_post t r r' → r' = r
  wait_pre : ThreadId → FAssn
  wait_post : ThreadId → Res → FAssn
  wait_plain_pre : ∀ (t : ThreadId) (r : Res), r.Plain → wait_pre t r
  wait_plain_post : ∀ (t : ThreadId) (r r' : Res), r.Plain → wait_post t r r' → r' = r
  startMany_wp : ∀ {γ : Type} {L : FLock γ} {E : FEvent γ} {W : FGroup E} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}, W.Fits L P U ok →
    P.cost = none → ∀ {p : Ptr}, p = W.S.ptr → ∀ (t : ThreadId) (g gx : γ) (n : BitVec 64),
    W.Lv g →
    (∀ G m, P.inv (upd G t g) m → W.pn (upd G t g) + n.toNat < 2 ^ 63 - 1) →
    (∀ G rY m m' old, G t = g → U G (rsum (W.S.cellsR m) rY) m →
      W.Rmw L t .add .relaxed (2 * n) old G rY m m' → P.inv (upd G t gx) m') →
    P.Gives env → ∀ (G : ThreadId → γ) (m : Mem) (d : Nat), P.inv (upd G t g) m →
    P.WP t (startMany p n) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧ P.inv (upd G' t gx) m')
      G m d
  finish_wp_resource : ∀ {γ : Type} {L : FLock γ} {E : FEvent γ} {W : FGroup E} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}, W.Fits L P U ok →
    P.cost = none → ∀ {p : Ptr}, p = W.S.ptr → ∀ (t : ThreadId) (g : γ) (gx : VClock → Bool → γ),
    W.Lv g → (∀ c b, L.part (gx c b) = L.part g) → (∀ c, E.ph (gx c true) = .out) →
    (∀ c, L.ph (gx c true) = .out ∨ L.ph (gx c true) = .gone) → (∀ c, E.sx (gx c true)) →
    (∀ c, E.GoneUnjoined L P t (gx c true)) →
    (∀ G m, P.inv (upd G t g) m → 0 < W.pn (upd G t g)) →
    (∀ G rY m m' old b, G t = g → U G (rsum (W.S.cellsR m) rY) m →
      W.Rmw L t .sub .acqRel 2 old G rY m m' → (b = true ↔ old = 3) →
      P.inv (upd G t (gx (m'.clocks[t]!) b)) m') →
    P.Gives env →
    ∀ (G : ThreadId → γ) (m : Mem) (d : Nat), finish_pre t (L.part g) → P.inv (upd G t g) m →
    P.WP t (finish p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ c r', finish_post t (L.part g) r' ∧
        (P.inv (upd G' t (L.setPart (gx c false) r')) m' ∨
          E.IsSet m' ∧ P.inv (upd G' t (L.setPart (E.set (gx c true) .sd) r')) m')) G m d
  wait_wp_resource : ∀ {γ : Type} {L : FLock γ} {E : FEvent γ} {W : FGroup E} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}, W.Fits L P U ok →
    P.cost = none → ∀ {p : Ptr}, p = W.S.ptr → ∀ (t : ThreadId) (g : γ) (gx : Bool → γ),
    W.Lv g → (∀ b, L.part (gx b) = L.part g) → E.ph (gx true) = .out → L.ph (gx true) = .out →
    E.wx (gx true) → ¬ E.wx (gx false) → (∀ c, W.fc (gx false) c → W.fc g c) →
    (∀ G m, P.inv (upd G t g) m → W.wa (upd G t g) = false) →
    (∀ G rY m m' old b, G t = g → U G (rsum (W.S.cellsR m) rY) m →
      W.Rmw L t .add .acquire 1 old G rY m m' → (b = true ↔ 0 < W.pn G) →
      P.inv (upd G t (gx b)) m') →
    (∀ G m, E.ph (G t) = .w1 → L.ph (G t) = .away → P.inv G m → ¬ E.IsSet m → 0 < W.pn G →
      P.Live t G m) →
    P.Gives env →
    ∀ (G : ThreadId → γ) (m : Mem) (d : Nat), wait_pre t (L.part g) → P.inv (upd G t g) m →
    P.WP t (wait p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ b r', wait_post t (L.part g) r' ∧ W.Done t (upd G' t (L.setPart (gx b) r')) m' ∧
        P.inv (upd G' t (L.setPart (gx b) r')) m') G m d

namespace WaitGroupImpl

variable {Tgt : Type} (I : WaitGroupImpl Tgt) {γ : Type} {L : FLock γ} {E : FEvent γ}
  {W : FGroup E} {P : Proto Tgt γ} {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}

/-- The finish rule for a caller with a positive unmetered fragment, which keeps its part. -/
theorem finish_wp (hW : W.Fits L P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = W.S.ptr)
    (t : ThreadId) (g : γ) (gx : VClock → Bool → γ) (hlv : W.Lv g)
    (hpart : ∀ c b, L.part (gx c b) = L.part g) (hph : ∀ c, E.ph (gx c true) = .out)
    (hlp : ∀ c, L.ph (gx c true) = .out ∨ L.ph (gx c true) = .gone) (hsx : ∀ c, E.sx (gx c true))
    (hj : ∀ c, E.GoneUnjoined L P t (gx c true))
    (hpn : ∀ G m, P.inv (upd G t g) m → 0 < W.pn (upd G t g))
    (hstep : ∀ G rY m m' old b, G t = g → U G (rsum (W.S.cellsR m) rY) m →
      W.Rmw L t .sub .acqRel 2 old G rY m m' → (b = true ↔ old = 3) →
      P.inv (upd G t (gx (m'.clocks[t]!) b)) m')
    (hgv : P.Gives I.env) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hu : 0 < (L.part g).gh.ac.frag .unmetered) (hi : P.inv (upd G t g) m) :
    P.WP t (I.finish p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ c, P.inv (upd G' t (gx c false)) m' ∨
        E.IsSet m' ∧ P.inv (upd G' t (E.set (gx c true) .sd)) m') G m d := by
  refine WP.mono ?_ (I.finish_wp_resource hW hcost hp t g gx hlv hpart hph hlp hsx hj hpn hstep
    hgv G m d (I.finish_unmetered_pre t _ hu) hi)
  rintro _ G' m' d' ⟨hd, hc, c, r', hr, h⟩
  have := I.finish_unmetered_post t _ r' hu hr
  subst this
  rw [← hpart c false, L.setPart_self, hpart c false, ← hpart c true,
    FEvent.setPart_set_self hW.toFits] at h
  exact ⟨hd, hc, c, h⟩

/-- The wait rule for a Plain caller, which keeps its part. -/
theorem wait_wp (hW : W.Fits L P U ok) (hcost : P.cost = none) {p : Ptr} (hp : p = W.S.ptr)
    (t : ThreadId) (g : γ) (gx : Bool → γ) (hlv : W.Lv g) (hpart : ∀ b, L.part (gx b) = L.part g)
    (hph : E.ph (gx true) = .out) (hlp : L.ph (gx true) = .out) (hwx : E.wx (gx true))
    (hnw : ¬ E.wx (gx false)) (hfc : ∀ c, W.fc (gx false) c → W.fc g c)
    (hwa : ∀ G m, P.inv (upd G t g) m → W.wa (upd G t g) = false)
    (hstep : ∀ G rY m m' old b, G t = g → U G (rsum (W.S.cellsR m) rY) m →
      W.Rmw L t .add .acquire 1 old G rY m m' → (b = true ↔ 0 < W.pn G) →
      P.inv (upd G t (gx b)) m')
    (hlive : ∀ G m, E.ph (G t) = .w1 → L.ph (G t) = .away → P.inv G m → ¬ E.IsSet m →
      0 < W.pn G → P.Live t G m)
    (hgv : P.Gives I.env) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hpl : (L.part g).Plain) (hi : P.inv (upd G t g) m) :
    P.WP t (I.wait p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ b, W.Done t (upd G' t (gx b)) m' ∧ P.inv (upd G' t (gx b)) m') G m d := by
  refine WP.mono ?_ (I.wait_wp_resource hW hcost hp t g gx hlv hpart hph hlp hwx hnw hfc hwa
    hstep hlive hgv G m d (I.wait_plain_pre t _ hpl) hi)
  rintro _ G' m' d' ⟨hd, hc, b, r', hr, h⟩
  have := I.wait_plain_post t _ r' hpl hr
  subst this
  rw [← hpart b, L.setPart_self] at h
  exact ⟨hd, hc, b, h⟩

end WaitGroupImpl

end Zig
