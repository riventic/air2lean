import ZigLean.Sep.Sync.Word

/-!
# The `seq_cst` ops at an all-`seq_cst` word

A shared word whose writes are all `seq_cst` (`Word.Ok` with the discipline `ALoc.AllSc`), used by
threads on the SC order (`Mem.scOff`, premise ORD-07), behaves as in an interleaving:

* `Ok.scLoad_native`: a `seq_cst` load returns the word's value (`Word.Holds`), not an older one;
* `Ok.scStore_native`: a `seq_cst` store makes its value the word's value;
* `Ok.scRmw_native`: a `seq_cst` RMW does both;
* `Ok.scCas_native`, `Ok.scWeakCas_native`: a `seq_cst` compare-exchange compares the word's value: a
  strong one fails only at another value, a weak one also spuriously, and a failure returns the
  word's value.

Each keeps the word, and the thread stays on the SC order: `m'.scOff = m.scOff`. So a protocol's
invariant can hold `m.onSc t` for its threads. The one more premise of a write is that no other
thread has compared the word in a futex wait (`Word.Uncompared`): the kernel's compare is no
`seq_cst` read, so the writer would leave the SC order (`Mem.writesCompared`).

Every completed op is also a native step of every disjoint frame and keeps the resource rest: a
load at every order (`atomicLoad_fstep`, `atomicLoad_rest`), a store by `scStore_fstep` and
`scStore_rest`, the others because they read the newest message (`Ok.scRmwNew`, `Ok.scCasNew` for
`atomicRmwD_fstep`, `cmpxchgD_fstep`, …). No op gives an error (`Ok.load_noErr_native` and the like,
for every discipline).
-/

namespace Zig

open Conc Proto Zig

namespace Conc.Word

variable {n nb : Nat} {W : Word n nb} {A : ThreadId → Prop}

variable (W) in
/-- No other thread has compared a byte of the word in a futex wait. -/
def Uncompared (m : Mem) : Prop := m.writesCompared W.b W.o nb .atomicWrite = false

/-- Another discipline for the same word: of a word that has only its first message, say. -/
theorem Ok.disc {D D' : ALoc → Prop} {m : Mem} (hw : W.Ok m A D)
    (h : ∀ i l, W.Loc m i l → D' l) : W.Ok m A D' :=
  ⟨hw.blk, hw.only, fun i l hl =>
    let ⟨h1, h2, _, h4⟩ := hw.loc i l hl
    ⟨h1, h2, h i l hl, h4⟩, hw.wfp, hw.val, hw.plain⟩

theorem isAcq_of_isSc {ord : AtomicOrder} (h : ord.isSc = true) : ord.isAcq = true := by
  cases ord <;> simp_all [AtomicOrder.isSc, AtomicOrder.isAcq]

theorem isRel_of_isSc {ord : AtomicOrder} (h : ord.isSc = true) : ord.isRel = true := by
  cases ord <;> simp_all [AtomicOrder.isSc, AtomicOrder.isRel]

/-- The preparation of an op at the word leaves the thread on the SC order. -/
theorem prepare_scOff {m m₁ : Mem} {li : Nat} {k : AccessKind}
    (hu : m.writesCompared W.b W.o nb k = false)
    (h : ((locIdx W.b W.o nb).run (m.recordAt W.b W.o nb k)).run = some (.ok (li, m₁))) :
    m₁.scOff = m.scOff := by
  obtain ⟨a, s, next, rfl⟩ := locIdx_updates h
  simp [Mem.recordAt, Mem.scOffIf, hu]

/-- A read is no write of a compared word. -/
theorem writesCompared_read (m : Mem) (b o len : Nat) :
    m.writesCompared b o len .atomicRead = false := rfl

/-- The preparation of an op compares nothing. -/
theorem Uncompared.prepare {m m₁ : Mem} {li : Nat} {k : AccessKind} (hu : W.Uncompared m)
    (h : ((locIdx W.b W.o nb).run (m.recordAt W.b W.o nb k)).run = some (.ok (li, m₁))) :
    W.Uncompared m₁ := by
  obtain ⟨a, s, next, rfl⟩ := locIdx_updates h
  exact hu

/-! ## The parts of an op -/

/-- An op's preparation at the word (its recorded access, its location), by a thread `t` on the SC
order, from `m` to `m₁`. -/
structure ScPrep (W : Word n nb) (A : ThreadId → Prop) (m : Mem) (t : ThreadId) (li : Nat)
    (l : ALoc) (m₁ : Mem) : Prop where
  loc : W.Loc m₁ li l
  get : m₁.atomics[li]! = l
  sc : l.AllSc
  ok : W.Ok m₁ A ALoc.AllSc
  hist : W.hist m₁ = W.hist m
  step : FStepIn (fun _ => none) m m₁
  cur : m₁.current = t
  lt : t < m₁.threads.size
  size : m₁.clocks.size = m₁.threads.size
  scOff : m₁.scOff = m.scOff
  onSc : m₁.onSc t = true

theorem Ok.scPrep {m m₁ : Mem} {t li : Nat} {k : AccessKind} (hw : W.Ok m A ALoc.AllSc)
    (hc : m.current = t) (ht : t < m.threads.size) (hcs : m.clocks.size = m.threads.size)
    (hk : k.isAtomic = true) (hs : m.onSc t = true) (hu : m.writesCompared W.b W.o nb k = false)
    (hp : ((locIdx W.b W.o nb).run (m.recordAt W.b W.o nb k)).run = some (.ok (li, m₁))) :
    ∃ l, ScPrep W A m t li l m₁ := by
  obtain ⟨l, hl, hw₁, hh₁, _⟩ := hw.prep_native hc ht hcs hk hp
  have hst := prepare_fstep (hF := fun _ => none) hw (by rw [hc, hcs]; exact ht)
    (fun _ _ _ => rfl) hp
  have hsc₁ : m₁.scOff = m.scOff := prepare_scOff hu hp
  exact ⟨l, hl, (loc_get hl).2.2, (hw₁.loc li l hl).2.2.1, hw₁, hh₁, hst, hst.current.trans hc,
    by rw [hst.threads]; exact ht, by rw [hst.size, hst.threads]; exact hcs, hsc₁,
    by unfold Mem.onSc at hs ⊢; rw [hsc₁]; exact hs⟩

namespace ScPrep

variable {m m₁ : Mem} {t li : Nat} {l : ALoc}

theorem allSc (h : ScPrep W A m t li l m₁) : (m₁.atomics[li]!).AllSc := h.get ▸ h.sc

theorem on (h : ScPrep W A m t li l m₁) : m₁.onSc m₁.current = true := h.cur ▸ h.onSc

/-- The write that a successful compare-exchange records keeps the prepared state. -/
theorem record (h : ScPrep W A m t li l m₁) (hu : W.Uncompared m₁) :
    ScPrep W A m t li l (m₁.recordAt W.b W.o nb .atomicWrite) := by
  obtain ⟨hw₂, hh₂⟩ := h.ok.record_native h.cur h.lt h.size (k := .atomicWrite) rfl
  have hct : m₁.current < m₁.clocks.size := by rw [h.cur, h.size]; exact h.lt
  have hu : m₁.writesCompared W.b W.o nb .atomicWrite = false := hu
  have hsc : (m₁.recordAt W.b W.o nb .atomicWrite).scOff = m₁.scOff := by
    simp [Mem.recordAt, Mem.scOffIf, hu]
  exact ⟨h.loc, h.get, h.sc, hw₂, hh₂.trans h.hist,
    h.step.trans (record_fstep h.ok hct (fun _ _ _ => rfl)), h.cur, h.lt,
    by simpa [Mem.recordAt] using h.size, hsc.trans h.scOff,
    by have := h.onSc; unfold Mem.onSc at this ⊢; rw [hsc]; exact this⟩

/-- **The read of the newest message by a `seq_cst` op**: it is the word's value, the word and the
SC order stay, and the thread adopts the message's release clock. -/
theorem read {ord : AtomicOrder} {v : BitVec n} {pos : Nat} (h : ScPrep W A m t li l m₁)
    (hw : W.Ok m A ALoc.AllSc) (ho : ord.isSc = true)
    (hpos : pos = (m₁.atomics[li]!).msgs.size - 1) (hfl : floorPos m₁ li ≤ pos)
    (hv : (intOfBytes n ((m₁.atomics[li]!).msgs[pos]!).bytes).run = some (.ok v)) :
    let M := loadM m₁ li ord ((m₁.atomics[li]!).msgs[pos]!)
    W.Holds m v ∧ W.Ok M A ALoc.AllSc ∧ W.hist M = W.hist m ∧ M.scOff = m.scOff ∧
      VClock.le (W.hist m)[(W.hist m).size - 1]!.relClock (M.clocks[t]!) = true := by
  have h0 := h.sc.ne
  have hweak := weakRead_allSc (pos := pos) h.allSc ho (by rw [hpos, h.get]; omega)
  rw [h.get] at hpos hv hweak
  have hlt : pos < l.msgs.size := by omega
  simp only [h.get]
  obtain ⟨-, hacq, hh, hw'⟩ := h.ok.read_native (ord := ord) h.loc
    (h.step.current.symm.trans h.cur) h.step (by rw [h.size]; exact h.lt) hlt hfl
  have hsz := hist_size h.loc
  refine ⟨?_, hw', hh.trans h.hist, ?_, ?_⟩
  · rw [hw.holds_last, ← h.hist, hsz, ← hpos]
    exact val_of h.loc hlt hv
  · rw [← h.scOff]; unfold loadM
    split <;> simp [acqM, Mem.leaveSc, Mem.scOffIf, hweak, observeM]
  · rw [← h.hist, hsz, ← hpos]
    exact hacq (isAcq_of_isSc ho)

/-- **The write after the newest message by a `seq_cst` RMW**: it read the word's value, its result is
the new one, the word and the SC order stay. -/
theorem rmw {ord : AtomicOrder} {old new : BitVec n} {pos : Nat} (h : ScPrep W A m t li l m₁)
    (hw : W.Ok m A ALoc.AllSc) (hA : A t) (ho : ord.isSc = true)
    (hpos : pos = (m₁.atomics[li]!).msgs.size - 1)
    (hv : (intOfBytes n ((m₁.atomics[li]!).msgs[pos]!).bytes).run = some (.ok old)) :
    let M := rmwM m₁ li pos ord ((m₁.atomics[li]!).msgs[pos]!) new
    W.Holds m old ∧ W.Holds M new ∧ W.Ok M A ALoc.AllSc ∧ M.scOff = m.scOff ∧
      W.hist M = (W.hist m).push (rmwEnt M t ord (W.hist m)[(W.hist m).size - 1]! new) ∧
      VClock.le (W.hist m)[(W.hist m).size - 1]!.relClock (M.clocks[t]!) = true := by
  have h0 := h.sc.ne
  have hweak := weakRead_allSc (pos := pos) h.allSc ho (by rw [hpos, h.get]; omega)
  rw [h.get] at hpos hv hweak
  subst hpos
  simp only [h.get]
  have hso : m₁.scOffIf (m₁.weakRead ord (l.msgs[l.msgs.size - 1]!)) = m₁.scOff := by
    rw [hweak]; rfl
  obtain ⟨hw', hh, hist, hacq⟩ := h.ok.rmwAtD_native (ord := ord) (new := new) h.loc h.cur h.lt hA
    h.size (fun m₂ hc₂ hs₂ => h.sc.push ho (by
      have : m₂.onSc m₂.current = true := by
        have := h.onSc
        rw [hc₂]; unfold Mem.onSc at this ⊢; rw [hs₂, hso]; exact this
      simp [rmwMsg, this])) rfl
  rw [h.hist] at hist hacq
  refine ⟨?_, hh, hw', ?_, hist, hacq (isAcq_of_isSc ho)⟩
  · rw [hw.holds_last, ← h.hist, hist_size h.loc]; exact val_of h.loc (by omega) hv
  · rw [← h.scOff]; unfold rmwM insertM observeM
    dsimp only
    split <;> split <;> (try split) <;> simp [acqM, Mem.leaveSc, hso]

end ScPrep

/-! ## The ops -/

/-- **A `seq_cst` load returns the word's value.** It keeps the word and its writes, the thread stays
on the SC order, and the thread adopts the release clock of the newest write. -/
theorem Ok.scLoad_native {m m' : Mem} {t c : Nat} {ord : AtomicOrder} {v : BitVec n}
    (hw : W.Ok m A ALoc.AllSc) (hc : m.current = t) (ht : t < m.threads.size)
    (hcs : m.clocks.size = m.threads.size) (ho : ord.isSc = true) (hs : m.onSc t = true)
    (h : ((atomicLoadAt c ord nb W.ptr).run m).run = some (.ok (v, m'))) :
    W.Holds m v ∧ W.Ok m' A ALoc.AllSc ∧ W.hist m' = W.hist m ∧ m'.scOff = m.scOff ∧
      VClock.le (W.hist m)[(W.hist m).size - 1]!.relClock (m'.clocks[t]!) = true := by
  obtain ⟨b, blk, o, li, m₁, pos, hacc, _, hp, hpos, hv, rfl⟩ := atomicLoadAt_ok h
  obtain ⟨blk₀, _, _, _, ha₀, _⟩ := hw.access
  rw [W.sz_eq, ha₀] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hP⟩ := hw.scPrep hc ht hcs rfl hs (writesCompared_read ..) hp
  exact hP.read hw ho (loadOpts_allSc hP.allSc ho hP.on hpos)
    (let ⟨_, hj⟩ := loadOpts_read hpos; floor_le hj) hv

/-- A `seq_cst` store goes to the end of an all-`seq_cst` word. -/
theorem Ok.scStoreEnd {m : Mem} {t : Nat} {ord : AtomicOrder} (hw : W.Ok m A ALoc.AllSc)
    (hc : m.current = t) (ht : t < m.threads.size) (hcs : m.clocks.size = m.threads.size)
    (ho : ord.isSc = true) (hs : m.onSc t = true) (hu : W.Uncompared m)
    ⦃li c slot : Nat⦄ ⦃m₁ : Mem⦄
    (hp : ((locIdx W.b W.o nb).run (m.recordAt W.b W.o nb .atomicWrite)).run = some (.ok (li, m₁)))
    (h : (storeSlots m₁ li ord)[c]? = some slot) : slot = (m₁.atomics[li]!).msgs.size :=
  let ⟨_, hP⟩ := hw.scPrep hc ht hcs rfl hs hu hp
  storeSlots_allSc hP.allSc ho hP.on h

/-- **A `seq_cst` store makes its value the word's value.** It keeps the word, and the thread stays
on the SC order. -/
theorem Ok.scStore_native {m m' : Mem} {t c : Nat} {ord : AtomicOrder} {v : BitVec n} {x : Unit}
    (hw : W.Ok m A ALoc.AllSc) (hc : m.current = t) (ht : t < m.threads.size) (hA : A t)
    (hcs : m.clocks.size = m.threads.size) (ho : ord.isSc = true) (hs : m.onSc t = true)
    (hu : W.Uncompared m)
    (h : ((atomicStoreAt c ord nb W.ptr v).run m).run = some (.ok (x, m'))) :
    W.Holds m' v ∧ W.Ok m' A ALoc.AllSc ∧ m'.scOff = m.scOff ∧
      W.hist m' = (W.hist m).push
        ⟨padTo (intSize n) (intBytes v), m'.clocks[t]!, m'.clocks[t]!⟩ := by
  obtain ⟨b, blk, o, li, m₁, slot, hacc, _, hp, hslot, hm'⟩ := atomicStoreAt_ok h
  obtain ⟨blk₀, _, _, _, _, ha₀⟩ := hw.access
  rw [W.sz_eq, ha₀] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hP⟩ := hw.scPrep hc ht hcs rfl hs hu hp
  have hse := storeSlots_allSc hP.allSc ho hP.on hslot
  rw [hP.get] at hse
  subst hse
  obtain ⟨hw', hh, hist, hcl⟩ := hP.ok.pushAt_native (m₂ := m₁) (M := m')
    (msg := storeMsg m₁ ord v) (new := v) hP.loc hP.lt hA rfl rfl rfl rfl
    (fun _ => VClock.le_refl _) rfl (by rw [← hP.cur]; rfl)
    (hP.sc.push ho (by simp [storeMsg, hP.on])) hm'
  refine ⟨hh, hw', ?_, ?_⟩
  · rw [hm']; unfold storeM insertM observeM
    dsimp only
    split <;> (try split) <;> exact hP.scOff
  · rw [hist, hP.hist]
    simp only [storeMsg, isRel_of_isSc ho, ↓reduceIte, hcl, hP.cur]

/-- **A `seq_cst` RMW reads the word's value and writes the result.** It keeps the word, and the
thread stays on the SC order. -/
theorem Ok.scRmw_native {m m' : Mem} {t c : Nat} {op : RmwOp} {signed : Bool} {ord : AtomicOrder}
    {v old : BitVec n} (hw : W.Ok m A ALoc.AllSc) (hc : m.current = t) (ht : t < m.threads.size)
    (hA : A t) (hcs : m.clocks.size = m.threads.size) (ho : ord.isSc = true)
    (hs : m.onSc t = true) (hu : W.Uncompared m)
    (h : ((atomicRmwAt c op signed ord nb W.ptr v).run m).run = some (.ok (old, m'))) :
    W.Holds m old ∧ W.Holds m' (op.apply signed old v) ∧ W.Ok m' A ALoc.AllSc ∧
      m'.scOff = m.scOff ∧
      W.hist m' = (W.hist m).push
        (rmwEnt m' t ord (W.hist m)[(W.hist m).size - 1]! (op.apply signed old v)) ∧
      VClock.le (W.hist m)[(W.hist m).size - 1]!.relClock (m'.clocks[t]!) = true := by
  obtain ⟨b, blk, o, li, m₁, pos, hacc, _, hp, hpos, hold, rfl⟩ := atomicRmwAt_ok h
  obtain ⟨blk₀, _, _, _, _, ha₀⟩ := hw.access
  rw [W.sz_eq, ha₀] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hP⟩ := hw.scPrep hc ht hcs rfl hs hu hp
  exact hP.rmw hw hA ho (loadOpts_allSc hP.allSc ho hP.on hpos) hold

variable (W) in
/-- What a `seq_cst` compare-exchange of `exp` by `new` with the result `r` did: a success found
`exp` and wrote `new`, a failure returned the word's value and wrote nothing (`strong`: that value
is not `exp`). -/
def ScCas (m m' : Mem) (t : ThreadId) (succ : AtomicOrder) (exp new : BitVec n) (strong : Prop)
    (r : Option (BitVec n)) : Prop :=
  (r = none ∧ W.Holds m exp ∧ W.Holds m' new ∧
    W.hist m' = (W.hist m).push (rmwEnt m' t succ (W.hist m)[(W.hist m).size - 1]! new)) ∨
  (∃ old, r = some old ∧ (strong → old ≠ exp) ∧ W.Holds m old ∧ W.hist m' = W.hist m)

/-- **A strong `seq_cst` compare-exchange compares the word's value**: it succeeds exactly when the
word holds `exp`, and a failure returns the word's value. It keeps the word, the thread stays on
the SC order, and it adopts the release clock of the newest write. -/
theorem Ok.scCas_native {m m' : Mem} {t c : Nat} {succ fail : AtomicOrder} {exp new : BitVec n}
    {r : Option (BitVec n)} (hw : W.Ok m A ALoc.AllSc) (hc : m.current = t)
    (ht : t < m.threads.size) (hA : A t) (hcs : m.clocks.size = m.threads.size)
    (h1 : succ.isSc = true) (h2 : fail.isSc = true) (hs : m.onSc t = true) (hu : W.Uncompared m)
    (h : ((cmpxchgAt c succ fail nb W.ptr exp new).run m).run = some (.ok (r, m'))) :
    W.ScCas m m' t succ exp new True r ∧ W.Ok m' A ALoc.AllSc ∧ m'.scOff = m.scOff ∧
      VClock.le (W.hist m)[(W.hist m).size - 1]!.relClock (m'.clocks[t]!) = true := by
  obtain ⟨b, blk, o, li, m₁, pos, old, hacc, _, hp, hpos, hold, hcase⟩ := cmpxchgAt_ok h
  obtain ⟨blk₀, _, _, _, _, ha₀⟩ := hw.access
  rw [W.sz_eq, ha₀] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hP⟩ := hw.scPrep hc ht hcs rfl hs (writesCompared_read ..) hp
  have hpe := casOpts_allSc hP.allSc h1 h2 hP.on hpos
  rcases hcase with ⟨rfl, rfl, _, rfl⟩ | ⟨hne, rfl, rfl⟩
  · rw [W.sz_eq]
    obtain ⟨ho, hn, hw', hsc, hh, hacq⟩ :=
      (hP.record (hu.prepare hp)).rmw (new := new) hw hA h1 hpe hold
    exact ⟨.inl ⟨rfl, ho, hn, hh⟩, hw', hsc, hacq⟩
  · obtain ⟨ho, hw', hh, hsc, hacq⟩ := hP.read hw h2 hpe (casOpts_floor hpos) hold
    exact ⟨.inr ⟨old, rfl, fun _ => hne, ho, hh⟩, hw', hsc, hacq⟩

/-- **A weak `seq_cst` compare-exchange compares the word's value**, as `Ok.scCas_native`, but it may
also fail at `exp`. -/
theorem Ok.scWeakCas_native {m m' : Mem} {t c : Nat} {succ fail : AtomicOrder} {exp new : BitVec n}
    {r : Option (BitVec n)} (hw : W.Ok m A ALoc.AllSc) (hc : m.current = t)
    (ht : t < m.threads.size) (hA : A t) (hcs : m.clocks.size = m.threads.size)
    (h1 : succ.isSc = true) (h2 : fail.isSc = true) (hs : m.onSc t = true) (hu : W.Uncompared m)
    (h : ((cmpxchgWeakAt c succ fail nb W.ptr exp new).run m).run = some (.ok (r, m'))) :
    W.ScCas m m' t succ exp new False r ∧ W.Ok m' A ALoc.AllSc ∧ m'.scOff = m.scOff ∧
      VClock.le (W.hist m)[(W.hist m).size - 1]!.relClock (m'.clocks[t]!) = true := by
  obtain ⟨b, blk, o, li, m₁, pos, spurious, old, hacc, _, hp, hpos, hold, hcase⟩ :=
    cmpxchgWeakAt_ok h
  obtain ⟨blk₀, _, _, _, _, ha₀⟩ := hw.access
  rw [W.sz_eq, ha₀] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hP⟩ := hw.scPrep hc ht hcs rfl hs (writesCompared_read ..) hp
  have hpe := weakCasOpts_allSc hP.allSc h1 h2 hP.on hpos
  rcases hcase with ⟨rfl, _, rfl, _, rfl⟩ | ⟨_, rfl, rfl⟩
  · rw [W.sz_eq]
    obtain ⟨ho, hn, hw', hsc, hh, hacq⟩ :=
      (hP.record (hu.prepare hp)).rmw (new := new) hw hA h1 hpe hold
    exact ⟨.inl ⟨rfl, ho, hn, hh⟩, hw', hsc, hacq⟩
  · obtain ⟨_, hread⟩ := weakCasOpts_read hpos
    obtain ⟨ho, hw', hh, hsc, hacq⟩ := hP.read hw h2 hpe (floor_le hread) hold
    exact ⟨.inr ⟨old, rfl, False.elim, ho, hh⟩, hw', hsc, hacq⟩

/-! ## Their steps -/

/-- A `seq_cst` RMW of a thread on the SC order reads the newest message of an all-`seq_cst` word. -/
theorem Ok.scRmwNew {m : Mem} {t : Nat} {ord : AtomicOrder} (hw : W.Ok m A ALoc.AllSc)
    (hc : m.current = t) (ht : t < m.threads.size) (hcs : m.clocks.size = m.threads.size)
    (ho : ord.isSc = true) (hs : m.onSc t = true) (hu : W.Uncompared m) : W.RmwNew m ord := by
  intro li c pos m₁ hp h
  obtain ⟨l, hP⟩ := hw.scPrep hc ht hcs rfl hs hu hp
  have := loadOpts_allSc hP.allSc ho hP.on h
  have := hP.allSc.ne
  omega

/-- A `seq_cst` compare-exchange of a thread on the SC order reads the newest message of an
all-`seq_cst` word. -/
theorem Ok.scCasNew {m : Mem} {t : Nat} {succ fail : AtomicOrder} {exp : BitVec n}
    (hw : W.Ok m A ALoc.AllSc) (hc : m.current = t) (ht : t < m.threads.size)
    (hcs : m.clocks.size = m.threads.size) (h1 : succ.isSc = true) (h2 : fail.isSc = true)
    (hs : m.onSc t = true) : W.CasNew m succ fail exp := by
  intro li c pos m₁ hp h _
  obtain ⟨l, hP⟩ := hw.scPrep hc ht hcs rfl hs (writesCompared_read ..) hp
  have := casOpts_allSc hP.allSc h1 h2 hP.on h
  have := hP.allSc.ne
  omega

/-- A completed `seq_cst` store is a native full-state step of every disjoint frame. -/
theorem scStore_fstep {m m' : Mem} {t c : Nat} {ord : AtomicOrder} {v : BitVec n} {x : Unit}
    {hF : Heap} (hw : W.Ok m A ALoc.AllSc) (hc : m.current = t) (ht : t < m.threads.size)
    (hcs : m.clocks.size = m.threads.size) (ho : ord.isSc = true) (hs : m.onSc t = true)
    (hu : W.Uncompared m) (hoff : ∀ x, W.o ≤ x → x < W.o + nb → hF (W.b, x) = none)
    (h : ((atomicStoreAt c ord nb W.ptr v).run m).run = some (.ok (x, m'))) : FStepIn hF m m' := by
  have hct : m.current < m.clocks.size := by rw [hc, hcs]; exact ht
  obtain ⟨li, m₁, l, hp, hl, hlen, hrec, hblocks, rfl⟩ :=
    atomicStoreD_prep hw hct (hw.scStoreEnd hc ht hcs ho hs hu) h
  obtain ⟨blk, hb, _⟩ := hw.access
  exact (prepare_fstep hw hct hoff hp).trans
    (storeM_fstep hl hlen hrec ⟨blk, by rw [hblocks]; exact hb⟩ hoff ord v)

/-- A completed `seq_cst` store keeps the resource rest. -/
theorem scStore_rest {m m' : Mem} {t c : Nat} {ord : AtomicOrder} {v : BitVec n} {x : Unit}
    (hw : W.Ok m A ALoc.AllSc) (hc : m.current = t) (ht : t < m.threads.size)
    (hcs : m.clocks.size = m.threads.size) (ho : ord.isSc = true) (hs : m.onSc t = true)
    (hu : W.Uncompared m)
    (h : ((atomicStoreAt c ord nb W.ptr v).run m).run = some (.ok (x, m'))) :
    RestStep W.In m m' := by
  have hct : m.current < m.clocks.size := by rw [hc, hcs]; exact ht
  obtain ⟨li, m₁, l, hp, hl, hlen, hrec, hblocks, rfl⟩ :=
    atomicStoreD_prep hw hct (hw.scStoreEnd hc ht hcs ho hs hu) h
  obtain ⟨blk, hb, hlive, hsize, _, hk, hlo⟩ := hw.blk
  exact (prepare_rest hw hct rfl hp).trans
    (storeM_rest hl hlen hrec (by rw [hblocks]; exact hb) hlive hsize hk hlo ord v)

end Conc.Word

end Zig
