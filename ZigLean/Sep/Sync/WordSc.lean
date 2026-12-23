import ZigLean.Sep.Sync.Word

/-!
# The `seq_cst` ops at an all-`seq_cst` word

A shared word whose writes are all `seq_cst` (`Word.Ok` with the discipline `ALoc.AllSc`), used by
threads on the SC order (`Mem.scOff`, premise ORD-07), behaves as in an interleaving:

* `Ok.scLoad_native`: a `seq_cst` load returns the word's value (`Word.Holds`), not an older one;
* `Ok.scStore_native`: a `seq_cst` store makes its value the word's value;
* `Ok.scRmw_native`: a `seq_cst` RMW does both.

Each keeps the word, and the thread stays on the SC order: `m'.scOff = m.scOff`. So a protocol's
invariant can hold `m.onSc t` for its threads. The one more premise of a write is that no other
thread has compared the word in a futex wait (`Word.Uncompared`): the kernel's compare is no
`seq_cst` read, so the writer would leave the SC order (`Mem.writesCompared`).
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
  obtain ⟨l, hl, hw₁, hh₁, _⟩ := hw.prep_native hc ht hcs rfl hp
  have hst := prepare_fstep (hF := fun _ => none) hw (by rw [hc, hcs]; exact ht)
    (fun _ _ _ => rfl) hp
  have hsc₁ : m₁.scOff = m.scOff := prepare_scOff (writesCompared_read ..) hp
  obtain ⟨_, h0, hD, _, _⟩ := hw₁.loc li l hl
  have hl0 := (loc_get hl).2.2
  have hon : m₁.onSc m₁.current = true := by
    rw [hst.current, hc]; unfold Mem.onSc at hs ⊢; rw [hsc₁]; exact hs
  have hpe := loadOpts_allSc (m := m₁) (li := li) (by rw [hl0]; exact hD) ho hon hpos
  have hweak := weakRead_allSc (m := m₁) (li := li) (by rw [hl0]; exact hD) ho (loadOpts_lt hpos)
  have hlt := loadOpts_lt hpos
  have hfl : floorPos m₁ li ≤ pos := let ⟨_, hj⟩ := loadOpts_read hpos; floor_le hj
  rw [hl0] at hpe hlt hv
  obtain ⟨-, hacq, hh, hw'⟩ := hw₁.read_native (ord := ord) hl hc hst
    (by rw [hst.size, hcs]; exact ht) hlt hfl
  have hsz := hist_size hl
  rw [hl0]
  refine ⟨?_, hw', by rw [hh, hh₁], ?_, ?_⟩
  · rw [hw.holds_last, ← hh₁, hsz, ← hpe]
    exact val_of hl hlt hv
  · rw [hl0] at hweak
    unfold loadM
    split <;> simp [acqM, Mem.leaveSc, Mem.scOffIf, hweak, observeM, hsc₁]
  · rw [← hh₁, hsz, ← hpe]
    exact hacq (isAcq_of_isSc ho)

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
  obtain ⟨l, hl, hw₁, hh₁, _⟩ := hw.prep_native hc ht hcs rfl hp
  have hst := prepare_fstep (hF := fun _ => none) hw (by rw [hc, hcs]; exact ht)
    (fun _ _ _ => rfl) hp
  have hsc₁ : m₁.scOff = m.scOff := prepare_scOff hu hp
  obtain ⟨_, h0, hD, _, _⟩ := hw₁.loc li l hl
  have hl0 := (loc_get hl).2.2
  have hc₁ : m₁.current = t := hst.current.trans hc
  have hon : m₁.onSc m₁.current = true := by
    rw [hc₁]; unfold Mem.onSc at hs ⊢; rw [hsc₁]; exact hs
  have hse := storeSlots_allSc (m := m₁) (li := li) (by rw [hl0]; exact hD) ho hon hslot
  rw [hl0] at hse
  subst hse
  obtain ⟨hw', hh, hist, hcl⟩ := hw₁.pushAt_native (m₂ := m₁) (M := m')
    (msg := storeMsg m₁ ord v) (new := v) hl (by rw [hst.threads]; exact ht) hA rfl rfl rfl rfl
    (fun _ => VClock.le_refl _) rfl (by rw [← hc₁]; rfl)
    (hD.push ho (by simp [storeMsg, hon])) hm'
  refine ⟨hh, hw', ?_, ?_⟩
  · rw [hm']; unfold storeM insertM observeM
    dsimp only
    split <;> (try split) <;> exact hsc₁
  · rw [hist, hh₁]
    simp only [storeMsg, isRel_of_isSc ho, ↓reduceIte, hcl, hc₁]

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
  obtain ⟨b, blk, o, li, m₁, pos, hacc, _, hp, hpos, hold, hm'⟩ := atomicRmwAt_ok h
  obtain ⟨blk₀, _, _, _, _, ha₀⟩ := hw.access
  rw [W.sz_eq, ha₀] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hl, hw₁, hh₁, _⟩ := hw.prep_native hc ht hcs rfl hp
  have hst := prepare_fstep (hF := fun _ => none) hw (by rw [hc, hcs]; exact ht)
    (fun _ _ _ => rfl) hp
  have hsc₁ : m₁.scOff = m.scOff := prepare_scOff hu hp
  obtain ⟨_, h0, hD, _, _⟩ := hw₁.loc li l hl
  have hl0 := (loc_get hl).2.2
  have hc₁ : m₁.current = t := hst.current.trans hc
  have hon : m₁.onSc m₁.current = true := by
    rw [hc₁]; unfold Mem.onSc at hs ⊢; rw [hsc₁]; exact hs
  have hpe := loadOpts_allSc (m := m₁) (li := li) (by rw [hl0]; exact hD) ho hon hpos
  have hweak := weakRead_allSc (m := m₁) (li := li) (by rw [hl0]; exact hD) ho (loadOpts_lt hpos)
  rw [hl0] at hpe hold hm' hweak
  rw [hpe] at hold hm' hweak
  have hso : m₁.scOffIf (m₁.weakRead ord (l.msgs[l.msgs.size - 1]!)) = m₁.scOff := by
    rw [hweak]; rfl
  obtain ⟨hw', hh, hist, hacq⟩ := hw₁.rmwAtD_native (M := m') hl hc₁
    (by rw [hst.threads]; exact ht) hA (by rw [hst.size, hst.threads]; exact hcs)
    (fun m₂ hc₂ hs₂ => hD.push ho (by
      have : m₂.onSc m₂.current = true := by
        rw [hc₂, ← hc₁]; unfold Mem.onSc at hon ⊢; rw [hs₂, hso]; exact hon
      simp [rmwMsg, this])) hm'
  have hsz := hist_size hl
  refine ⟨?_, hh, hw', ?_, by rw [hist, hh₁], by rw [← hh₁]; exact hacq (isAcq_of_isSc ho)⟩
  · rw [hw.holds_last, ← hh₁, hsz]; exact val_of hl (by omega) hold
  · rw [hm']; unfold rmwM insertM observeM
    dsimp only
    split <;> split <;> (try split) <;> simp [acqM, Mem.leaveSc, hso, hsc₁]

end Conc.Word

end Zig
