import ZigLean.Sep.Sync.Word
import ZigLean.Conc.PtrAtomic
import ZigLean.Conc.PtrAtomicLemmas

/-!
# Pointer loads and stores at a shared word

A shared word that holds a pointer (`Zig.Ptr` or `Option Zig.Ptr`: any `Enc` type `α` of 8 bytes) is
the `Conc.Word 64 8` whose bytes and messages decode at `α` (`Word.EncVal α`, the value clause of
`Word.Ok`). A pointer's bytes keep its provenance and are no integer, so the integer clause
(`Word.IntVal`) does not hold of them. The ops are those of `ZigLean/Mem/AtomicPtr.lean`, at every
order; their facts are the ones of the integer ops (`ZigLean/Sep/Sync/Word.lean`):

- `Ok.loadPtr_noErr`, `Ok.storePtr_noErr`: no op at the word throws.
- `Ok.loadPtr_native`: a load reads a write that is not older than the thread's floor, and an acquire
  load joins its release clock. `Ok.storePtr_native`: a store of a thread that the newest write
  happened before (`Word.Last`) appends its write.
- `loadPtr_rest`, `loadPtr_fstep`, `storePtr_rest`, `storePtr_fstep`: the op is a step at the word's
  bytes, which every other resource survives.
- `LocDisc.Any`: the discipline that asks nothing of the order of the writes.
-/

namespace Zig

open Conc Conc.Proto

/-- The discipline of a word that is read and written with any order: none. A store goes to the end
by the clock of its thread (`Conc.Word.Last`), not by a fact about the older writes. -/
abbrev ALoc.Any (_ : VClock → Prop) (_ : ALoc) : Prop := True

instance : Conc.Word.LocDisc ALoc.Any where
  first _ _ := trivial
  mono _ _ := trivial
  both _ _ := trivial

namespace Conc.Word

variable {W : Word 64 8} {A : ThreadId → Prop} {D : (VClock → Prop) → ALoc → Prop}
  {α : Type} [Enc α]

/-- The bytes decode at `α`: what the messages of a pointer word hold. -/
abbrev EncVal (α : Type) [Enc α] (bs : Array Byte) : Prop :=
  ∃ v : α, (Enc.decode bs : Result α).run = some (.ok v)

/-- The value of a write, at `α`. -/
def Entry.Enc (x : Entry) (v : α) : Prop := (Enc.decode x.bytes : Result α).run = some (.ok v)

theorem Entry.Enc.inj {x : Entry} {v v' : α} (h : x.Enc v) (h' : x.Enc v') : v = v' := by
  unfold Entry.Enc at h h'; rw [h] at h'; cases h'; rfl

/-- The write of a pointer store by `t` with the value `v`; `M` is the memory after it. -/
def storePtrEnt (M : Mem) (t : ThreadId) (ord : AtomicOrder) (v : α) : Entry :=
  ⟨Enc.encode v, M.clocks[t]!, if ord.isRel then M.clocks[t]! else #[]⟩

theorem storePtrEnt_enc [LawfulEnc α] {M : Mem} {t : ThreadId} {ord : AtomicOrder} {v : α} :
    (storePtrEnt M t ord v).Enc v := by
  unfold storePtrEnt Entry.Enc
  rw [LawfulEnc.decode_encode]; rfl

/-! ## The load -/

/-- An admitted pointer load at the word does not throw. -/
theorem Ok.loadPtr_noErr [LocDisc D] {m : Mem} {c : Nat} {ord : AtomicOrder}
    (hw : W.Ok m A D (EncVal α)) (ht : m.current < m.threads.size) (hA : A m.current)
    (hcs : m.clocks.size = m.threads.size)
    (hcr : c < loadCount 64 ord 8 W.ptr m ∨ loadCount 64 ord 8 W.ptr m = 0 ∧ c = 0)
    (e : Error) : ((atomicLoadPtrAt α c ord 8 W.ptr).run m).run ≠ some (.error e) := by
  obtain ⟨blk, ha, _, hnr, hloc⟩ := hw.prep_ok ht hA (k := .atomicRead) rfl
  refine atomicLoadPtrAt_noErr (loadPrep_noErr (by simpa using ha) (by simpa using hnr)
    (by simpa using hloc)) (fun li opts m₁ hp => ?_) e
  obtain ⟨b, blk', o, ha', _, hl, rfl⟩ := loadPrep_ok hp
  simp only [Bool.false_eq_true, ↓reduceIte] at ha' hl
  rw [ha] at ha'; cases ha'
  obtain ⟨h0, _, hval⟩ := hw.opts_native ht hcs rfl hl
  have hne := loadOpts_ne (li := li) (ord := ord) (rmw := false) h0
  have hcnt : loadCount 64 ord 8 W.ptr m = (loadOpts m₁ li ord false).size := by
    unfold loadCount; rw [optCount_eq hp]
  have hc : c < (loadOpts m₁ li ord false).size := by rw [hcnt] at hcr; omega
  exact ⟨_, Array.getElem?_eq_getElem hc,
    hval _ (loadOpts_lt (Array.getElem?_eq_getElem hc))⟩

/-- A completed pointer load is the preparation and the read of a message at or above the floor. -/
theorem loadPtr_prep [LocDisc D] {DV : Array Byte → Prop} {m m' : Mem} {c : Nat} {ord : AtomicOrder}
    {v : α} (hw : W.Ok m A D DV)
    (h : ((atomicLoadPtrAt α c ord 8 W.ptr).run m).run = some (.ok (v, m'))) :
    ∃ li m₁ l pos,
      ((locIdx W.b W.o 8).run (m.recordAt W.b W.o 8 .atomicRead)).run = some (.ok (li, m₁)) ∧
      W.Loc m₁ li l ∧ l.len = 8 ∧ pos < l.msgs.size ∧ floorPos m₁ li ≤ pos ∧
      (Enc.decode (l.msgs[pos]!).bytes : Result α).run = some (.ok v) ∧
      m' = loadM m₁ li ord (l.msgs[pos]!) := by
  obtain ⟨b, blk, o, li, m₁, pos, hacc, _, hp, hpos, hv, rfl⟩ := atomicLoadPtrAt_ok h
  obtain ⟨blk₀, _, _, _, hacc₀, _⟩ := hw.access
  rw [W.sz_eq, hacc₀] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hl, hlen, _⟩ := prepare hw rfl hp
  have hl0 := (loc_get hl).2.2
  obtain ⟨_, hj⟩ := loadOpts_read hpos
  have hlt := readOpts_lt hj
  rw [hl0] at hlt hv ⊢
  exact ⟨li, m₁, l, pos, hp, hl, hlen, hlt, floor_le hj, hv, rfl⟩

/-- **A completed pointer load**: the write that it read, with its value, the floor, the acquire fact,
and the word's history and validity. -/
theorem Ok.loadPtr_native [LocDisc D] {DV : Array Byte → Prop} {m m' : Mem} {t c : Nat}
    {ord : AtomicOrder} {v : α} (hw : W.Ok m A D DV) (hc : m.current = t) (ht : t < m.threads.size)
    (hcs : m.clocks.size = m.threads.size)
    (h : ((atomicLoadPtrAt α c ord 8 W.ptr).run m).run = some (.ok (v, m'))) :
    ∃ j, j < (W.hist m).size ∧ (W.hist m)[j]!.Enc v ∧ Floor (W.hist m) (m.clocks[t]!) j ∧
      (ord.isAcq = true → VClock.le (W.hist m)[j]!.relClock (m'.clocks[t]!) = true) ∧
      W.hist m' = W.hist m ∧ W.Ok m' A D DV := by
  obtain ⟨li, m₁, l, pos, hp, hl, -, hlt, hfl, hv, rfl⟩ := loadPtr_prep hw h
  obtain ⟨l', hl', hw₁, hh₁, _⟩ := hw.prep_native hc ht hcs rfl hp
  obtain ⟨-, rfl⟩ := loc_unique hl hl'
  have hs := prepare_fstep (hF := fun _ => none) hw (by rw [hc, hcs]; exact ht)
    (fun _ _ _ => rfl) hp
  have hct : t < m₁.clocks.size := by rw [hs.size, hcs]; exact ht
  obtain ⟨hfloor, hacq, hh, hw'⟩ := hw₁.read_native (ord := ord) hl hc hs hct hlt hfl
  refine ⟨pos, by rw [← hh₁, hist_size hl]; exact hlt, ?_, by rw [← hh₁]; exact hfloor,
    by rw [← hh₁]; exact hacq, by rw [hh, hh₁], hw'⟩
  rw [← hh₁, hist_get hl hlt]
  unfold Entry.Enc ent
  rw [← getElem!_pos l.msgs _ hlt]; exact hv

/-- A completed pointer load keeps the resource rest. -/
theorem loadPtr_rest [LocDisc D] {DV : Array Byte → Prop} {m m' : Mem} {c : Nat} {ord : AtomicOrder}
    {v : α} (hw : W.Ok m A D DV) (hc : m.current < m.clocks.size)
    (h : ((atomicLoadPtrAt α c ord 8 W.ptr).run m).run = some (.ok (v, m'))) :
    RestStep W.In m m' := by
  obtain ⟨li, m₁, l, pos, hp, hl, hlen, -, -, -, rfl⟩ := loadPtr_prep hw h
  have hs := prepare_fstep (hF := fun _ => none) hw hc (fun _ _ _ => rfl) hp
  have hr := prepare_rest hw hc rfl hp
  exact hr.trans (loadM_rest hr.live hl hlen (hs.cur hc) ord _)

/-- A completed pointer load is a step of every frame without the word's bytes. -/
theorem loadPtr_fstep [LocDisc D] {DV : Array Byte → Prop} {m m' : Mem} {c : Nat} {ord : AtomicOrder}
    {v : α} {hF : Heap} (hw : W.Ok m A D DV) (hc : m.current < m.clocks.size)
    (hoff : ∀ x, W.o ≤ x → x < W.o + 8 → hF (W.b, x) = none)
    (h : ((atomicLoadPtrAt α c ord 8 W.ptr).run m).run = some (.ok (v, m'))) : FStepIn hF m m' := by
  obtain ⟨li, m₁, l, pos, hp, hl, hlen, -, -, -, rfl⟩ := loadPtr_prep hw h
  have hs := prepare_fstep hw hc hoff hp
  exact hs.trans (FStepIn.loadM (hs.cur hc) ord _ (loc_notIn hl hlen hoff))

/-! ## The store -/

/-- An admitted pointer store at the word does not throw. -/
theorem Ok.storePtr_noErr [LocDisc D] {DV : Array Byte → Prop} {m : Mem} {c : Nat} {ord : AtomicOrder}
    {v : α} (hw : W.Ok m A D DV) (ht : m.current < m.threads.size) (hA : A m.current)
    (hcs : m.clocks.size = m.threads.size)
    (hcr : c < storeCount 64 ord 8 W.ptr m ∨ storeCount 64 ord 8 W.ptr m = 0 ∧ c = 0)
    (e : Error) : ((atomicStorePtrAt c ord 8 W.ptr v).run m).run ≠ some (.error e) := by
  obtain ⟨blk, _, haw, hnr, hloc⟩ := hw.prep_ok ht hA (k := .atomicWrite) rfl
  refine atomicStorePtrAt_noErr (storePrep_noErr haw hnr hloc) (fun li slots m₁ hp => ?_) e
  obtain ⟨b, blk', o, ha', _, hl, rfl⟩ := storePrep_ok hp
  rw [haw] at ha'; cases ha'
  obtain ⟨h0, -, -⟩ := hw.opts_native ht hcs rfl hl
  have hne := storeSlots_ne (ord := ord) h0
  have hcnt : storeCount 64 ord 8 W.ptr m = (storeSlots m₁ li ord).size := by
    unfold storeCount; rw [optCount_eq hp]
  omega

/-- A completed pointer store of a thread that the newest write happened before is the preparation
and the new newest message. -/
theorem storePtr_prep [LocDisc D] {DV : Array Byte → Prop} {m m' : Mem} {c : Nat} {ord : AtomicOrder}
    {v : α} {x : Unit} (hw : W.Ok m A D DV) (hc : m.current < m.clocks.size) (hn : W.Last m)
    (h : ((atomicStorePtrAt c ord 8 W.ptr v).run m).run = some (.ok (x, m'))) :
    ∃ li m₁ l,
      ((locIdx W.b W.o 8).run (m.recordAt W.b W.o 8 .atomicWrite)).run = some (.ok (li, m₁)) ∧
      W.Loc m₁ li l ∧ l.len = 8 ∧ W.Rec m₁ m₁.current ∧ m₁.blocks = m.blocks ∧
      m' = storePtrM m₁ li l.msgs.size ord v := by
  obtain ⟨b, blk, o, li, m₁, slot, hacc, _, hp, hslot, rfl⟩ := atomicStorePtrAt_ok h
  obtain ⟨blk₀, _, _, _, _, ha⟩ := hw.access
  rw [W.sz_eq, ha] at hacc
  rw [W.sz_eq] at hp
  cases hacc
  obtain ⟨l, hl, hlen, _⟩ := prepare hw rfl hp
  obtain ⟨hrec, _, hblocks⟩ := prepare_rec hc hp
  have := hw.storeEnd hn hp hslot
  rw [(loc_get hl).2.2] at this
  exact ⟨li, m₁, l, hp, hl, hlen, hrec, hblocks, by rw [this]⟩

/-- The message of a pointer store at the end of the word's location is a step of a disjoint frame. -/
theorem storePtrM_fstep {m : Mem} {li : Nat} {l : ALoc} {hF : Heap}
    (hl : W.Loc m li l) (hlen : l.len = 8) (hrec : W.Rec m m.current)
    (hb : ∃ blk, m.blocks[W.b]? = some blk)
    (hoff : ∀ x, W.o ≤ x → x < W.o + 8 → hF (W.b, x) = none) (ord : AtomicOrder) (v : α) :
    FStepIn hF m (storePtrM m li l.msgs.size ord v) := by
  obtain ⟨blk, hb⟩ := hb
  obtain ⟨e, he, heb, heo, hel, hec⟩ := hrec
  obtain ⟨hlb, hlo⟩ := loc_at hl
  have hl0 := (loc_get hl).2.2
  have hnot := loc_notIn hl hlen hoff
  have := (FStepIn.insertLast (hF := hF) (hR := Heap.empty) (li := li) (blk := blk)
    (msg := storePtrMsg m ord v) (by rw [hl0, hlb]; exact hb) hnot
    (Mem.MsgCovAt.of_entry (X := #[]) he (by rw [hl0, hlb]; exact heb) (by rw [hl0, hlo]; exact heo)
      hel (fun _ _ _ => ALoc.CovBy.empty) (.inl hec.symm) (by
        simp only [storePtrMsg]; cases ord.isRel <;> simp))).trans
    (FStepIn.observe m.nextMsg ((not_congr insertM_in).mpr hnot))
  rwa [hl0] at this

/-- A completed pointer store is a step of every frame without the word's bytes. -/
theorem storePtr_fstep [LocDisc D] {DV : Array Byte → Prop} {m m' : Mem} {c : Nat} {ord : AtomicOrder}
    {v : α} {x : Unit} {hF : Heap} (hw : W.Ok m A D DV) (hc : m.current < m.clocks.size)
    (hn : W.Last m) (hoff : ∀ x, W.o ≤ x → x < W.o + 8 → hF (W.b, x) = none)
    (h : ((atomicStorePtrAt c ord 8 W.ptr v).run m).run = some (.ok (x, m'))) : FStepIn hF m m' := by
  obtain ⟨li, m₁, l, hp, hl, hlen, hrec, hblocks, rfl⟩ := storePtr_prep hw hc hn h
  obtain ⟨blk, hb, _⟩ := hw.access
  exact (prepare_fstep hw hc hoff hp).trans
    (storePtrM_fstep hl hlen hrec ⟨blk, by rw [hblocks]; exact hb⟩ hoff ord v)

/-- A completed pointer store keeps the resource rest. `hsz`: the pointer's bytes fill the word. -/
theorem storePtr_rest [LocDisc D] {DV : Array Byte → Prop} {m m' : Mem} {c : Nat} {ord : AtomicOrder}
    {v : α} {x : Unit} (hsz : (Enc.encode v).size = 8) (hw : W.Ok m A D DV)
    (hc : m.current < m.clocks.size) (hn : W.Last m)
    (h : ((atomicStorePtrAt c ord 8 W.ptr v).run m).run = some (.ok (x, m'))) :
    RestStep W.In m m' := by
  obtain ⟨li, m₁, l, hp, hl, hlen, hrec, hblocks, rfl⟩ := storePtr_prep hw hc hn h
  obtain ⟨blk, hb, hlive, hsize, _, hk, hlo⟩ := hw.blk
  exact (prepare_rest hw hc rfl hp).trans
    (pushM_rest (m₂ := m₁) (msg := storePtrMsg m₁ ord v) hl (by rw [hblocks]; exact hb) hlive hsize hk
      hlo rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ hsz rfl
      (storePtrM_fstep hl hlen hrec ⟨blk, by rw [hblocks]; exact hb⟩ (fun _ _ _ => rfl) ord v))

/-- **A completed pointer store** of a thread that the newest write happened before: the write is the
word's newest, at the thread's clock, and the word stays valid. `hD`: the discipline admits it. -/
theorem Ok.storePtr_native [LocDisc D] [LawfulEnc α] {m m' : Mem} {t c : Nat} {ord : AtomicOrder}
    {v : α} {x : Unit} (hsz : (Enc.encode v).size = 8) (hw : W.Ok m A D (EncVal α))
    (hc : m.current = t) (ht : t < m.threads.size) (hA : A t)
    (hcs : m.clocks.size = m.threads.size) (hn : W.Last m)
    (hD : ∀ B (l : ALoc) msg, D B l → D B { l with msgs := l.msgs.push msg })
    (h : ((atomicStorePtrAt c ord 8 W.ptr v).run m).run = some (.ok (x, m'))) :
    W.Ok m' A D (EncVal α) ∧ W.hist m' = (W.hist m).push (storePtrEnt m' t ord v) ∧
      VClock.le (m.clocks[t]!) (m'.clocks[t]!) = true := by
  subst hc
  have hct : m.current < m.clocks.size := by rw [hcs]; exact ht
  obtain ⟨li, m₁, l, hp, hl, -, -, -, hm'⟩ := storePtr_prep hw hct hn h
  obtain ⟨l', hl', hw₁, hh₁, -⟩ := hw.prep_native rfl ht hcs rfl hp
  obtain ⟨-, rfl⟩ := loc_unique hl hl'
  have hst := prepare_fstep (hF := fun _ => none) hw hct (fun _ _ _ => rfl) hp
  obtain ⟨hw', -, hist, hcl⟩ := hw₁.pushBytes_native (m₂ := m₁) (M := m')
    (msg := storePtrMsg m₁ ord v) hl (by rw [hst.threads]; exact ht) hA rfl rfl rfl rfl
    (fun _ => VClock.le_refl _) hsz
    ⟨v, by show (Enc.decode (Enc.encode v) : Result α).run = _; rw [LawfulEnc.decode_encode]; rfl⟩
    (by rw [← hst.current]; rfl) (hD _ _ _ (hw₁.loc li l hl).2.2.1) hm'
  refine ⟨hw', ?_, by rw [hcl]; exact hst.clock _⟩
  rw [hist, hh₁]
  simp only [storePtrMsg, storePtrEnt, hcl, hst.current]

end Conc.Word
end Zig
