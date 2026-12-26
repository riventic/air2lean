import ZigLean.Sep.Sync.Event
import ZigLean.Sep.Sync.WordNewest

/-!
# The wait group, over full-state resources

A wait group (`Thread.WaitGroup` of 0.14.1 and 0.15.2) is a `usize` state word (`2 ·` the pending
finishes `+ 1` once a thread waits) and, 8 bytes behind it, a futex event
(`ZigLean/Sep/Sync/Event.lean`). `startMany(n)` adds `2n` (relaxed); `finish` subtracts 2
(acq-rel) and sets the event if it read 3, the last pending finish with a waiter; `wait` adds 1
(acquire) and waits at the event if a finish is pending; `isDone` reads whether a finish is pending;
`reset` stores 0 and resets the event. This module is the component once for
every protocol that has such a group (`FGroup`, its invariant `FGroup.Inv`, the protocol
`FGroup.Fits`), and the contract of its code (`WaitGroupImpl`). An implementation walks its code
with the rules here and those of its event (`EventImpl`).

- **The group** (`FGroup E`): the state word `S`, the live set `Lv` of the threads that may still
  access it, and three functions of the ghost values that the protocol chooses: the pending
  finishes `pn`, whether a thread waits `wa`, and the clocks `fc` that finishes recorded.
- **The roles** are the event's: `E.wx` is the waiter that read a pending finish, `E.sx` the
  thread whose finish read 3, until its set.
- **The invariant** (`FGroup.Inv`): the word's newest write is `2 · pn + wa`; its release clock is
  above every recorded finish, or the finish is of an earlier use and happened before every thread
  that may access the state; the event's current round has an `is_set` write only when nothing is
  pending, above every recorded finish, and at most once; with a waiter and nothing pending the
  event is set or its setter is on its way (no lost wakeup).
- **The waiter's return** (`FGroup.Done`): nothing is pending, every recorded finish happened
  before the waiter's next step, and so did the setter's write of the event. The protocol records
  the finisher's clock in `fc`, so the waiter sees what each finisher wrote before its finish.
- **Any number of threads** may start and finish, and any number of finishes may be pending
  (below `2 ^ 63 - 1`, std's assertion).

- **A second use**: after its wait returned, a thread that no other one shares the group with may
  `reset` it (`FGroup.MayClear`, `FEvent.MayReset`). Between the store of 0 and the event's reset it
  is at `FGroup.rs`. A group without a `reset` keeps the default (`rs` is empty).

**Scope.** One waiter at a time: std's `wait` asserts that no other thread waits, and so does
`EventImpl`'s rule. The state word is 64 bits wide, as in every supported target.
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
  /-- A thread in `reset`: it cleared the state and has not reset the event yet. By default none: a
  group that is waited on once. -/
  rs : γ → Prop := fun _ => False

namespace FGroup

variable {γ : Type} {E : FEvent γ} (W : FGroup E)

/-- The newest write of the state word. -/
abbrev newest (m : Mem) : Word.Entry := (W.S.hist m)[(W.S.hist m).size - 1]!

/-- The group's invariant (module doc). -/
structure Inv (L : FLock γ) (G : ThreadId → γ) (m : Mem) : Prop where
  /-- The state word is `2 · pn + wa`, without a wrap. -/
  gv : (W.newest m).Val (BitVec.ofNat 64 (2 * W.pn G + (W.wa G).toNat))
  room : 2 * W.pn G + 1 < 2 ^ 64
  /-- The state's release clock is above every recorded finish, or the finish (of an earlier use)
  happened before every thread that may access the state. -/
  gw : ∀ u c, W.fc (G u) c → VClock.le c (W.newest m).relClock = true ∨
    ∀ v, W.Lv (G v) → VClock.le c (m.clocks[v]!) = true
  /-- The waiter did its `add(1)`, or its wait returned and the group is in `reset`; it is one
  thread. -/
  wx : ∀ u, E.wx (G u) → W.wa G = true ∨ (∃ v, W.rs (G v)) ∧ E.ph (G u) = .out
  wx1 : ∀ u v, E.wx (G u) → E.wx (G v) → u = v
  /-- An `is_set` write of the event's current round: nothing is pending, a thread waits (or the
  group is in `reset`, by the only thread that may access it), and the write is above every
  recorded finish. -/
  set : ∀ j < (E.W.hist m).size, FEvent.Cur (E.W.hist m) j →
    (E.W.hist m)[j]!.Val (2 : BitVec 32) →
    W.pn G = 0 ∧ (W.wa G = true ∨ ∃ u, W.rs (G u) ∧ ∀ v, W.Lv (G v) → v = u) ∧
      ∀ u c, W.fc (G u) c → VClock.le c (E.W.hist m)[j]!.clock = true
  /-- There is at most one. -/
  one : ∀ i < (E.W.hist m).size, ∀ j < (E.W.hist m).size,
    FEvent.Cur (E.W.hist m) i → FEvent.Cur (E.W.hist m) j →
    (E.W.hist m)[i]!.Val (2 : BitVec 32) → (E.W.hist m)[j]!.Val (2 : BitVec 32) → i = j
  /-- No lost wakeup: with a waiter and nothing pending the event is set, or its setter runs. -/
  last : ∀ u, E.wx (G u) → W.wa G = true → W.pn G = 0 →
    E.IsSet m ∨ ∃ v, v < m.threads.size ∧ E.sx (G v) ∧
      (L.ph (G v) = .out ∨ L.ph (G v) = .gone)

/-- **What the waiter `t` knows when its `wait` returns** (module doc); if it waited at the event
(`E.wx`), the event is set. -/
def Done (t : ThreadId) (G : ThreadId → γ) (m : Mem) : Prop :=
  W.pn G = 0 ∧ (∀ u c, W.fc (G u) c → VClock.le c (m.clocks[t]!) = true) ∧
    (∀ j < (E.W.hist m).size, FEvent.Cur (E.W.hist m) j →
      (E.W.hist m)[j]!.Val (2 : BitVec 32) →
      VClock.le (E.W.hist m)[j]!.clock (m.clocks[t]!) = true) ∧ (E.wx (G t) → E.IsSet m)

/-- What an op at the state word keeps (the facts of the word rules, `FLock.wp_wordRmw`): the word
for the live set, every cell off it, the event's writes, and the lock's invariant at the ghost
values before the op. -/
def Quiet (L : FLock γ) (G : ThreadId → γ) (rY : Res) (m m' : Mem) : Prop :=
  W.S.Ok m' (fun u => W.Lv (G u)) ∧
  (∀ hF : Heap, (∀ x, W.S.o ≤ x → x < W.S.o + 8 → hF (W.S.b, x) = none) → FStepIn hF m m') ∧
  E.W.hist m' = E.W.hist m ∧
  L.Inv G (rsum (W.S.cellsR m') rY) m'

/-- **An RMW of the state word by `t`**, as the protocol sees it: it read the newest write `old`,
its own write is the newest and continues the release sequence, and it changes nothing else (the
facts of `FLock.wp_wordRmw`). The lock's invariant after it is at the ghost values before it. -/
def Rmw (L : FLock γ) (t : ThreadId) (op : RmwOp) (ord : AtomicOrder) (v old : BitVec 64)
    (G : ThreadId → γ) (rY : Res) (m m' : Mem) : Prop :=
  m.current = t ∧ (∀ l, W.S.In l → rY.heap l = none) ∧ (W.newest m).Val old ∧
  W.S.Holds m' (op.apply false old v) ∧
  W.S.hist m' = (W.S.hist m).push (Word.rmwEnt m' t ord (W.newest m) (op.apply false old v)) ∧
  (ord.isAcq = true → VClock.le (W.newest m).relClock (m'.clocks[t]!) = true) ∧
  W.Quiet L G rY m m'

/-- **The store of 0 to the state word by `t`** (`reset`): its write is the newest and starts a
round of the word (`Word.storeEnt`). -/
def Clear (L : FLock γ) (t : ThreadId) (ord : AtomicOrder) (G : ThreadId → γ) (rY : Res)
    (m m' : Mem) : Prop :=
  m.current = t ∧ (∀ l, W.S.In l → rY.heap l = none) ∧ W.S.Holds m' (0 : BitVec 64) ∧
  W.S.hist m' = (W.S.hist m).push (Word.storeEnt m' t ord (0 : BitVec 64)) ∧
  W.Quiet L G rY m m'

/-- **A load of the state word by `t`** (`isDone`): it read `v` from a write `j` that no write
which happened before `t` follows, and an acquire load is after that write's release clock. -/
def Load (L : FLock γ) (t : ThreadId) (ord : AtomicOrder) (v : BitVec 64)
    (G : ThreadId → γ) (rY : Res) (m m' : Mem) : Prop :=
  m.current = t ∧ (∀ l, W.S.In l → rY.heap l = none) ∧
  (∃ j < (W.S.hist m).size, (W.S.hist m)[j]!.Val v ∧
    Word.Floor (W.S.hist m) (m.clocks[t]!) j ∧
    (ord.isAcq = true → VClock.le (W.S.hist m)[j]!.relClock (m'.clocks[t]!) = true)) ∧
  W.S.hist m' = W.S.hist m ∧ W.Quiet L G rY m m'

/-- **`t` (at `g`) may clear the state** (`reset`) in every state of the protocol where it is at
`g`: no other thread may access it, and its newest write happened before `t`. -/
abbrev MayClear {Tgt : Type} (P : Proto Tgt γ) (t : ThreadId) (g : γ) : Prop :=
  ∀ G m, G t = g → P.inv G m →
    (∀ u, W.Lv (G u) → u = t) ∧ W.S.Last { m with current := t }

/-- **No write that `t` (at `g`) can read has the waiting bit**: std's assertion in `isDone`. -/
abbrev Unwaited {Tgt : Type} (P : Proto Tgt γ) (t : ThreadId) (g : γ) : Prop :=
  ∀ G m, G t = g → P.inv G m → ∀ j < (W.S.hist m).size,
    Word.Floor (W.S.hist m) (m.clocks[t]!) j →
    ∀ b : BitVec 64, (W.S.hist m)[j]!.Val b → b &&& 1 = 0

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

/-! ## The state's ops -/

/-- The event's writes stay over a step on the state word's cells: the event is 8 bytes behind. -/
theorem Fits.event_hist (hW : W.Fits L P U ok) {G : ThreadId → γ} {rX : Res} {m m' : Mem}
    (hU : U G rX m)
    (hA : ∀ hF : Heap, (∀ x, W.S.o ≤ x → x < W.S.o + 8 → hF (W.S.b, x) = none) →
      FStepIn hF m m') (hr : RestStep W.S.In m m') : E.W.hist m' = E.W.hist m := by
  have he := W.ptr_e
  simp only [Word.ptr, Ptr.add, Ptr.mk.injEq] at he
  exact (Word.preserve_apart (W := W.S) ((hW.sub G _ m hU).2 E.W rfl).1 hA
    (fun l hl => hr.heap l hl) (.inr (.inl (by omega)))).2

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
  have hAt : Word.Acts (fun u => W.Lv (G₁ u)) m₁ :=
    ⟨by rw [hc₁, ← hL₁.w.csize]; exact hcl, by show W.Lv (G₁ _); rw [hc₁, hg₁]; exact hlv⟩
  exact h k hk G₁ rY m₁ m' old hg₁ ((hA (fun _ => none) (fun _ _ _ => rfl)).current.trans hc₁)
    hL₁ hU ((hW.ginv G₁ _ m₁ hU).old_toNat hv) ⟨hc₁, hY, hv, hH, hh, hacq, hw', hA,
      hW.event_hist hU hA (Word.atomicRmw_rest hw hAt (hc₁ ▸ hcl) hr), hL⟩

/-- **`reset`'s store of 0** by `t` at `g`, when it may clear the state (`MayClear`). -/
theorem Fits.wp_clear (hW : W.Fits L P U ok) (hcost : P.cost = none) {σ : Type} {s : σ}
    {ord : AtomicOrder} {v : BitVec 64} (hv : v = 0) {gr : γ} (hlv : W.Lv g)
    (hsole : W.MayClear P t g)
    (hstep : ∀ G rY m m', G t = g → U G (rsum (W.S.cellsR m) rY) m →
      W.Clear L t ord G rY m m' → P.inv (upd G t gr) m')
    {G : ThreadId → γ} {m : Mem} {n : Nat} (hi : P.inv (upd G t g) m)
    {Q : Unit × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m', m'.current = t → P.inv (upd G₁ t gr) m' →
      Q ((), s) G₁ m' k) :
    P.WP t ((atomicStoreC ord 8 W.S.ptr v : CM Tgt σ Unit).run s) Q G m n := by
  subst hv
  refine FLock.wp_wordStore hW.toFits hW.rest hW.apL hi hsole
    (fun k hk G₁ rY m₁ m' hg₁ hc₁ hU hL₁ hY hH hh hw' hw hcl hlast ⟨c, x, hr⟩ hA _ hL => ?_)
    hcost hlv
  exact h k hk G₁ m' ((hA (fun _ => none) (fun _ _ _ => rfl)).current.trans hc₁)
    (hstep G₁ rY m₁ m' hg₁ hU ⟨hc₁, hY, hH, hh, hw', hA,
      hW.event_hist hU hA (Word.atomicStoreD_rest hw (hc₁ ▸ hcl) (hw.storeEnd hlast) hr), hL⟩)

/-- **`isDone`'s load** (acquire) by `t` at `g`: std's assertion holds (`Unwaited`), and `t` goes to
`gx b`, `b` iff it read no pending finish. -/
theorem Fits.wp_poll (hW : W.Fits L P U ok) (hcost : P.cost = none) {σ : Type} {s : σ}
    {gx : Bool → γ} (hlv : W.Lv g) (heven : W.Unwaited P t g)
    (hstep : ∀ G rY m m' v b, G t = g → U G (rsum (W.S.cellsR m) rY) m →
      W.Load L t .acquire v G rY m m' → (b = true ↔ v = 0) → P.inv (upd G t (gx b)) m')
    {G : ThreadId → γ} {m : Mem} {n : Nat} (hi : P.inv (upd G t g) m)
    {Q : BitVec 64 × σ → (ThreadId → γ) → Mem → Nat → Prop}
    (h : ∀ k, n = k + 1 → ∀ G₁ m' (v : BitVec 64), m'.current = t → v &&& 1 = 0 →
      P.inv (upd G₁ t (gx (v / 2 == 0))) m' → Q (v, s) G₁ m' k) :
    P.WP t ((atomicLoadC (n := 64) .acquire 8 W.S.ptr : CM Tgt σ (BitVec 64)).run s) Q G m n := by
  refine FLock.wp_wordLoad hW.toFits hW.rest hW.apL hi
    (fun k hk G₁ rY m₁ m' v j hg₁ hc₁ hU hL₁ hY hj hv hfl hacq hh hw' hw hcl ⟨c, hr⟩ hA _ _ hL =>
      ?_) hcost hlv
  have hev := heven G₁ m₁ hg₁ ((hW.inv G₁ m₁).mpr ⟨_, hL₁, hU⟩) j hj hfl v hv
  refine h k hk G₁ m' v ((hA (fun _ => none) (fun _ _ _ => rfl)).current.trans hc₁) hev
    (hstep G₁ rY m₁ m' v _ hg₁ hU ⟨hc₁, hY, ⟨j, hj, hv, hfl, hacq⟩, hh, hw', hA,
      hW.event_hist hU hA (Word.atomicLoad_rest hw (hc₁ ▸ hcl) hr), hL⟩ ?_)
  rw [beq_iff_eq]
  refine ⟨fun h0 => BitVec.eq_of_toNat_eq ?_, fun h0 => by rw [h0]; rfl⟩
  have h1 := congrArg BitVec.toNat h0
  have h2 := congrArg BitVec.toNat hev
  rw [BitVec.toNat_and, show (1 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod] at h2
  rw [BitVec.toNat_udiv, show (2 : BitVec 64).toNat = 2 from rfl] at h1
  change _ = 0 at h1 h2
  show v.toNat = 0
  omega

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
    ∀ j < (E.W.hist m).size, FEvent.Cur (E.W.hist m) j →
      (E.W.hist m)[j]!.Val (1 : BitVec 32) →
      VClock.le (E.W.hist m)[j]!.clock (m.clocks[t]!) = true := by
  obtain ⟨rX, -, hU⟩ := (hW.inv _ m).mp hi
  have hI := hW.ginv _ rX m hU
  have hE := (hW.sub _ rX m hU).1
  have hwt : E.wx (upd G t g t) := by rw [upd_self]; exact hwx
  refine ⟨fun u hu hw => hu (hI.wx1 u t (hE.wx u ?_) hwt), fun j hj hcur hv => ?_⟩
  · rw [upd_ne _ _ hu]; exact hw
  · obtain ⟨u, hu, hc⟩ := hE.wby j hj hcur hv
    rwa [hI.wx1 u t hu hwt] at hc

/-- **The waiter's sleep is no deadlock** if the protocol shows it while a finish is pending: with
none pending, the thread whose finish read 3 is about to set the event. -/
theorem Fits.live (hW : W.Fits L P U ok) {G : ThreadId → γ} {m : Mem} (ht : E.ph (G t) = .w1)
    (hi : P.inv G m) (hs : ¬ E.IsSet m) (hl : 0 < W.pn G → P.Live t G m) : P.Live t G m := by
  rcases Nat.eq_zero_or_pos (W.pn G) with h0 | h0
  · obtain ⟨rX, hL, hU⟩ := (hW.inv G m).mp hi
    have hE := (hW.sub G rX m hU).1
    have hI := hW.ginv G rX m hU
    have hwx := hE.wx t (.inr ht)
    have hwa : W.wa G = true := (hI.wx t hwx).resolve_right fun h => by
      rw [h.2] at ht; cases ht
    obtain ⟨v, hv, hsx, hlv⟩ := (hI.last t hwx hwa h0).resolve_left hs
    intro _ hall
    rcases hall v hv with h | h | h
    · exact hW.fin_sx _ h hsx
    · have := hL.w.notQ (t := v) (by rcases hlv with e | e <;> simp only [FLock.pl, e] <;> decide)
        (by rcases hlv with e | e <;> simp only [FLock.pl, e] <;> decide)
        (by rcases hlv with e | e <;> simp only [FLock.pl, e] <;> decide)
      rw [this] at h; cases h
    · exact hW.joins_sx _ h hsx
  · exact hl h0

/-- **A thread with the waiter's role that is out of the event's code and of the lock's keeps the
waiting bit**: the protocol admits its step into the event's wait (`FLock.Fits.enterWait`), and a
waiter in it has done its `add(1)` (`Inv.wx`). So a thread whose wait slept has to be `gone` for
the lock while it resets the group (`WaitGroupImpl.reset_wp` at `L.ph gr = .gone`): the event's
invariant names it as the writer of `waiting` (`FEvent.Inv.wby`), so it keeps the role until the
event's reset, and the store of 0 before that clears the waiting bit. It comes back to the lock by
`FLock.Inv.back`. -/
theorem Fits.waiter_out (hW : W.Fits L P U ok) {G : ThreadId → γ} {m : Mem} (hi : P.inv G m)
    (hwx : E.wx (G t)) (he : E.ph (G t) = .out) (hl : L.ph (G t) = .out) : W.wa G = true := by
  have hi' : P.inv (upd G t (G t)) m := by rw [upd_same]; exact hi
  obtain ⟨hone, hhb⟩ := hW.entry hwx hi'
  have hI := hW.invG (hW.toFits.enterWait he hl hwx hone hhb hi')
  have hwa : W.wa (upd G t (E.set (G t) .w0)) = true :=
    (hI.wx t (by rw [upd_self]; exact (E.wx_set _ _).mpr hwx)).resolve_right fun h => by
      rw [upd_self, E.ph_set] at h; cases h.2
  have h1 := hI.old_toNat hI.gv
  have h2 := (hW.invG hi).old_toNat hI.gv
  rw [h1, hwa] at h2
  cases h : W.wa G
  · rw [h] at h2; simp at h2; omega
  · rfl

/-- **A waiter that entered the event at `g` and sleeps while a finish is pending is in no
deadlock**: the client's premise of `WaitGroupImpl.wait_wp`, for the thread's own place in the
client (`FEvent.Moved`). -/
abbrev SleepLive {Tgt : Type} (L : FLock γ) (W : FGroup E) (P : Proto Tgt γ) (t : ThreadId)
    (g : γ) : Prop :=
  ∀ G₁ m₁, E.Moved L g (G₁ t) → E.ph (G₁ t) = .w1 → L.ph (G₁ t) = .away → P.inv G₁ m₁ →
    ¬ E.IsSet m₁ → 0 < W.pn G₁ → P.Live t G₁ m₁

/-- The event's premise (`FEvent.SleepLive`) from the group's: `Fits.live`. -/
theorem Fits.sleepLive (hW : W.Fits L P U ok) (h : W.SleepLive L P t g) : E.SleepLive L P t g :=
  fun G₁ m₁ hm h1 h2 h3 h4 => hW.live h1 h3 h4 (h G₁ m₁ hm h1 h2 h3 h4)

/-- **After the event's wait**: the waiter synchronized with the one set. -/
theorem Fits.done_set (hW : W.Fits L P U ok) {G : ThreadId → γ} {m : Mem} (hi : P.inv G m)
    (hs : E.IsSet m) (hy : E.Synced t m) : W.Done t G m := by
  obtain ⟨rX, -, hU⟩ := (hW.inv G m).mp hi
  have hI := hW.ginv G rX m hU
  have hE := hW.sub G rX m hU
  have hpos := FEvent.hist_pos (hE.2 E.W rfl).1
  have hle : ∀ j < (E.W.hist m).size, FEvent.Cur (E.W.hist m) j →
      (E.W.hist m)[j]!.Val (2 : BitVec 32) →
      VClock.le (E.W.hist m)[j]!.clock (m.clocks[t]!) = true := fun j hj hc hv =>
    hE.1.synced_first hy hj hc hv fun i hij hc' hv' => by
      have := hI.one i (by omega) j hj hc' hc hv' hv; omega
  obtain ⟨h0, -, hc⟩ := hI.set _ (by omega) FEvent.Cur.last hs
  exact ⟨h0, fun u c h => VClock.le_trans (hc u c h) (hle _ (by omega) FEvent.Cur.last hs), hle,
    fun _ => hs⟩

/-- **An acquire op of `t` that read a state with nothing pending and no waiter**: every recorded
finish happened before `t`'s next step, and the event is not set, so `t` (at `g'` without the
waiter's role) knows what a waiter knows. `t` was in the live set and not in `reset`. -/
theorem Inv.done_zero {G : ThreadId → γ} {m m' : Mem} {g' : γ} (hI : W.Inv L G m)
    (hw : W.wa G = false) (hlv : W.Lv (G t)) (hrs : ¬ W.rs (G t))
    (hacq : VClock.le (W.newest m).relClock (m'.clocks[t]!) = true)
    (hck : VClock.le (m.clocks[t]!) (m'.clocks[t]!) = true) (hhE : E.W.hist m' = E.W.hist m)
    (hpn : W.pn (upd G t g') = 0) (hfc : ∀ c, W.fc g' c → W.fc (G t) c) (hnw : ¬ E.wx g') :
    W.Done t (upd G t g') m' := by
  refine ⟨hpn, fun u c h => ?_, fun j hj hc hv => ?_, fun h => absurd (by rwa [upd_self] at h) hnw⟩
  · have h' : W.fc (G u) c := by
      by_cases e : u = t
      · subst e; rw [upd_self] at h; exact hfc c h
      · rwa [upd_ne _ _ e] at h
    exact (hI.gw u c h').elim (VClock.le_trans · hacq) fun h => VClock.le_trans (h t hlv) hck
  · rw [hhE] at hj hc hv
    rcases (hI.set j hj hc hv).2.1 with h | ⟨u, hu, hs⟩
    · rw [hw] at h; cases h
    · exact absurd (by rw [hs t hlv]; exact hu) hrs

/-- **After an `add(1)` that read 0**: nothing was pending, no thread set the event, and the
acquire read every recorded finish; the thread does not take the waiter's role. -/
theorem Fits.done_add (hW : W.Fits L P U ok) {G : ThreadId → γ} {rY : Res} {m m' : Mem}
    {old : BitVec 64} {g' : γ} (hI : W.Inv L G m) (h0 : W.pn G = 0) (hw : W.wa G = false)
    (hr : W.Rmw L t .add .acquire 1 old G rY m m') (hlv : W.Lv (G t)) (hrs : ¬ W.rs (G t))
    (hfc : ∀ c, W.fc g' c → W.fc (G t) c) (hnw : ¬ E.wx g') (hi : P.inv (upd G t g') m') :
    W.Done t (upd G t g') m' := by
  have ho := hI.old_toNat hr.2.2.1
  have hn := (hW.invG hi).old_toNat hr.val
  obtain ⟨-, -, -, -, -, hacq, -, hA, hhE, -⟩ := hr
  have ho0 : old = 0 := BitVec.eq_of_toNat_eq (by rw [ho, h0, hw]; rfl)
  subst ho0
  refine hI.done_zero hw hlv hrs (hacq rfl) ((hA (fun _ => none) fun _ _ _ => rfl).clock t) hhE
    ?_ hfc hnw
  have h1 : (RmwOp.apply .add false (0 : BitVec 64) 1).toNat = 1 := by decide
  rw [h1] at hn; have := Bool.toNat_le (W.wa (upd G t g')); omega

/-- **After an `isDone` that read 0** by a thread that is after every write that follows a write of
0 (`hz`, e.g. the thread that does every start): the write it read is the newest, so nothing is
pending, and `t` knows what a waiter knows (`Done`). -/
theorem Load.done {G : ThreadId → γ} {rY : Res} {m m' : Mem} {g' : γ} (hI : W.Inv L G m)
    (hr : W.Load L t .acquire (0 : BitVec 64) G rY m m')
    (hz : ∀ j < (W.S.hist m).size, (W.S.hist m)[j]!.Val (0 : BitVec 64) →
      ∀ k, j < k → k < (W.S.hist m).size →
        VClock.le (W.S.hist m)[k]!.clock (m.clocks[t]!) = true)
    (hlv : W.Lv (G t)) (hrs : ¬ W.rs (G t)) (hpn : W.pn (upd G t g') = W.pn G)
    (hfc : ∀ c, W.fc g' c → W.fc (G t) c) (hnw : ¬ E.wx g') :
    W.pn G = 0 ∧ W.wa G = false ∧ W.Done t (upd G t g') m' := by
  obtain ⟨-, -, ⟨j, hj, hv, hfl, hacq⟩, -, -, hA, hhE, -⟩ := hr
  have hjn : j = (W.S.hist m).size - 1 := by
    refine Nat.le_antisymm (by omega) (Nat.le_of_not_lt fun hlt => ?_)
    have := hfl _ (by omega) (hz j hj hv _ hlt (by omega))
    omega
  subst hjn
  have ho := hI.old_toNat hv
  rw [show (0 : BitVec 64).toNat = 0 from rfl] at ho
  have h0 : W.pn G = 0 := by omega
  have hw : W.wa G = false := by
    cases h : W.wa G
    · rfl
    · rw [h] at ho; simp at ho
  exact ⟨h0, hw, hI.done_zero hw hlv hrs (hacq rfl)
    ((hA (fun _ => none) fun _ _ _ => rfl).clock t) hhE (hpn.trans h0) hfc hnw⟩

/-- **`wait`'s `add(1)`** (acquire) with no thread waiting: std's assertion holds (the state is
even); the thread takes the waiter's role iff a finish is pending, else it is done. -/
theorem Fits.wp_waitAdd (hW : W.Fits L P U ok) (hcost : P.cost = none) {σ : Type} {s : σ}
    {gx : Bool → γ} (hlv : W.Lv g) (hrs : ¬ W.rs g) (hnw : ¬ E.wx (gx false))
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
      hW.done_add (hW.ginv G₁ _ m₁ hU) h0 hw hr (hg ▸ hlv) (hg ▸ hrs)
        (by rw [hg]; exact hfc) hnw hi', hi'⟩
  · exact .inl ⟨gt_half (by omega), hstep G₁ rY m₁ m' old true hg hU hr (iff_of_true rfl h0)⟩

/-- A join call (`Thread.claim`) keeps the group's invariant. -/
theorem Inv.claim {G : ThreadId → γ} {m : Mem} {u : ThreadId} {rec : ThreadRec}
    (h : W.Inv L G m) : W.Inv L G (m.claimed u rec) :=
  { h with last := by rw [claimed_size]; exact h.last }

end FGroup

/-- **A wait-group implementation** in generated code: `startMany(wg, n)`, `finish(wg)`, `wait(wg)`,
`reset(wg)` and `isDone(wg)` with the rules that a client uses, for every protocol that keeps the
group next to a lock (`W.Fits L P U ok`) and counts no turns. The group is at `W.S.ptr`, its event 8 bytes behind.

- `startMany_wp`: the thread goes from `g` to `gx`. The protocol keeps room for `n` more finishes
  (std's assertion), and its invariant holds after the `add(2n)` (`hstep`).
- `finish_wp_resource`: a finish is pending (`hpn`: a finish without a start has no rule). The
  thread goes to `gx c b` with the clock `c` of its `sub(2)`, `b` iff it read 3; the protocol's
  invariant holds after it (`hstep`). A thread that read 3 has the setter's role (`E.sx`) and sets
  the event; it returns at the event's `sd`, with the event set if no thread may reset it. The
  finisher is out of the lock's code or left it for good (`gone`, premise THR-12: `FEvent.GoneUnjoined`).
- `wait_wp_resource`: no thread waited before (`hwa`, std's assertion). The thread goes to `gx b`,
  `b` iff a finish was pending; then it has the waiter's role (`E.wx`) and waits at the event. The
  protocol shows that its sleep while a finish is pending is no deadlock (`FGroup.SleepLive`: in the
  states that differ from its own only in its places); with none
  pending the group shows it (`FGroup.Fits.live`). It returns with `FGroup.Done`: nothing pending,
  and every recorded finish and the event's set happened before its next step. So a `wait` that
  returns early has no instance.
- `reset_wp`: no other thread may access the state (`FGroup.MayClear`), nor the event after the
  state is cleared (`FEvent.MayReset`). The thread goes from `g` to `gr` with the store of 0
  (`FGroup.rs gr` if the event was set), and returns with the event unset by its reset
  (`FEvent.ResetBy`); then the protocol takes it out of `reset` by its own ghost step, and the
  group can be used again.
- `isDone_wp`: no thread waits as far as the thread can see (`FGroup.Unwaited`, std's assertion).
  The thread goes to `gx b` with the result `b`: a finish is pending in the write that it read, or
  not. A thread that is after every start knows more: the group is done (`FGroup.Load.done`).

`startMany`'s `hstep`, `finish`'s and `wait`'s get the RMW's facts (`FGroup.Rmw`), `reset`'s the
store's (`FGroup.Clear`), `isDone`'s the load's (`FGroup.Load`), and each the rest before it. Their
invariant after it includes the group's (`FGroup.Fits.ginv`): the count, the clocks and the roles
that `Inv` ties to the state word.

**Limits.** One waiter at a time (module doc). In a group that is reset (`FEvent.rx`), another
thread may reset the event between the last finish's write and its wake, so `finish` says that the
event is set only for a one-shot event (`FEvent.OneShot`).

The caller parts follow the event's (`EventImpl`): a Plain caller admits `wait` and keeps its part,
a positive unmetered fragment admits `finish` and keeps it; `wait_wp` and `finish_wp` are
derived. -/
structure WaitGroupImpl (Tgt : Type) where
  startMany : Ptr → BitVec 64 → ConcM Tgt Unit
  finish : Ptr → ConcM Tgt Unit
  wait : Ptr → ConcM Tgt Unit
  reset : Ptr → ConcM Tgt Unit
  isDone : Ptr → ConcM Tgt Bool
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
          (E.OneShot → E.IsSet m') ∧
            P.inv (upd G' t (L.setPart (E.set (gx c true) .sd) r')) m')) G m d
  wait_wp_resource : ∀ {γ : Type} {L : FLock γ} {E : FEvent γ} {W : FGroup E} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}, W.Fits L P U ok →
    P.cost = none → ∀ {p : Ptr}, p = W.S.ptr → ∀ (t : ThreadId) (g : γ) (gx : Bool → γ),
    W.Lv g → ¬ W.rs g → (∀ b, L.part (gx b) = L.part g) → E.ph (gx true) = .out →
    L.ph (gx true) = .out →
    E.wx (gx true) → ¬ E.wx (gx false) → (∀ c, W.fc (gx false) c → W.fc g c) →
    (∀ G m, P.inv (upd G t g) m → W.wa (upd G t g) = false) →
    (∀ G rY m m' old b, G t = g → U G (rsum (W.S.cellsR m) rY) m →
      W.Rmw L t .add .acquire 1 old G rY m m' → (b = true ↔ 0 < W.pn G) →
      P.inv (upd G t (gx b)) m') →
    W.SleepLive L P t (gx true) →
    P.Gives env →
    ∀ (G : ThreadId → γ) (m : Mem) (d : Nat), wait_pre t (L.part g) → P.inv (upd G t g) m →
    P.WP t (wait p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ b r', wait_post t (L.part g) r' ∧ W.Done t (upd G' t (L.setPart (gx b) r')) m' ∧
        P.inv (upd G' t (L.setPart (gx b) r')) m') G m d
  reset_wp : ∀ {γ : Type} {L : FLock γ} {E : FEvent γ} {W : FGroup E} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}, W.Fits L P U ok →
    P.cost = none → ∀ {p : Ptr}, p = W.S.ptr → ∀ (t : ThreadId) (g gr : γ),
    W.Lv g → W.MayClear P t g →
    (∀ G rY m m', G t = g → U G (rsum (W.S.cellsR m) rY) m →
      W.Clear L t .relaxed G rY m m' → P.inv (upd G t gr) m') →
    E.ph gr = .out → (L.ph gr = .out ∨ L.ph gr = .gone) → E.MayReset P t gr →
    ∀ (G : ThreadId → γ) (m : Mem) (d : Nat), P.inv (upd G t g) m →
    P.WP t (reset p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧ E.ResetBy t m' ∧
      P.inv (upd G' t gr) m') G m d
  isDone_wp : ∀ {γ : Type} {L : FLock γ} {E : FEvent γ} {W : FGroup E} {P : Proto Tgt γ}
    {U : (ThreadId → γ) → Res → Mem → Prop} {ok : γ → Prop}, W.Fits L P U ok →
    P.cost = none → ∀ {p : Ptr}, p = W.S.ptr → ∀ (t : ThreadId) (g : γ) (gx : Bool → γ),
    W.Lv g → W.Unwaited P t g →
    (∀ G rY m m' v b, G t = g → U G (rsum (W.S.cellsR m) rY) m →
      W.Load L t .acquire v G rY m m' → (b = true ↔ v = 0) → P.inv (upd G t (gx b)) m') →
    ∀ (G : ThreadId → γ) (m : Mem) (d : Nat), P.inv (upd G t g) m →
    P.WP t (isDone p) (fun b G' m' d' => d' < d ∧ m'.current = t ∧ P.inv (upd G' t (gx b)) m')
      G m d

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
        (E.OneShot → E.IsSet m') ∧ P.inv (upd G' t (E.set (gx c true) .sd)) m') G m d := by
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
    (hlive : W.SleepLive L P t (gx true))
    (hgv : P.Gives I.env) (G : ThreadId → γ) (m : Mem) (d : Nat)
    (hpl : (L.part g).Plain) (hi : P.inv (upd G t g) m)
    (hrs : ¬ W.rs g := by exact fun h => h) :
    P.WP t (I.wait p) (fun _ G' m' d' => d' < d ∧ m'.current = t ∧
      ∃ b, W.Done t (upd G' t (gx b)) m' ∧ P.inv (upd G' t (gx b)) m') G m d := by
  refine WP.mono ?_ (I.wait_wp_resource hW hcost hp t g gx hlv hrs hpart hph hlp hwx hnw hfc hwa
    hstep hlive hgv G m d (I.wait_plain_pre t _ hpl) hi)
  rintro _ G' m' d' ⟨hd, hc, b, r', hr, h⟩
  have := I.wait_plain_post t _ r' hpl hr
  subst this
  rw [← hpart b, L.setPart_self] at h
  exact ⟨hd, hc, b, h⟩

end WaitGroupImpl

end Zig
