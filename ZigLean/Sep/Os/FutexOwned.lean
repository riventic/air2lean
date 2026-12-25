import ZigLean.Sep.Atomic.Atomic
import ZigLean.Sep.Os.OsFutex
import ZigLean.Sep.Thread.ThreadFacts

/-!
# The kernel's compare of a futex word that the thread owns

A thread may wait on a word whose plain bytes are its own (`up (bytesAt …)`): no other thread
stores to it, so the wait ends by a wake, an interrupt or a mismatch. The kernel's compare
(`Os.futexWord`) is an atomic load. At owned bytes it does not throw, reads the bytes' value and
gives the bytes back: `FTTriple.atomicLoad_own` for an atomic load of any width,
`FTTriple.futexWord_own` for the compare. The load puts an atomic location over the bytes, so the
resource comes back without its tag constraints (`Res.untag`, `Holds.untag_of`); one that has none
(`r.untag = r`) comes back exactly. `FOwned.futexWord` is the compare at a part of a protocol whose
parts own the memory.
-/

namespace Zig

open FAssn Conc Conc.Proto

/-- **After a step that changes no byte and puts an atomic location over bytes of `r`**, as an
atomic load at owned bytes does, the memory holds `r` without its tag constraints. -/
theorem Holds.untag_of {m m' : Mem} {r rF : Res} (hh : Holds m r rF) {b : BlockId} {o len : Nat}
    (hown : ∀ x, o ≤ x → x < o + len → r.heap (b, x) ≠ none) (hbl : m'.blocks = m.blocks)
    (htag : ∀ b' x, if Covers b' x (b, o, len) then tagOf (shapes m') b' x = some (o, len)
      else tagOf (shapes m') b' x = none ∨ tagOf (shapes m') b' x = tagOf (shapes m) b' x)
    (hkn : KMono m m' ∧ KeepsExt m m' ∧ MemAuth.Keep m m') : Holds m' r.untag rF := by
  have hu := hh.untag
  refine ⟨hu.disj, hu.heap.of_whole ⟨by rw [heap_of_blocks hbl]; exact hu.heap.whole.1,
    fun l fc hl => ?_⟩ fun _ => id, hu.know.trans hkn.1, hu.knowF.trans hkn.1,
    hu.ghost.keep hkn.2.1 hkn.1.size_le hkn.2.2⟩
  obtain ⟨x, y⟩ := l
  by_cases hc : Covers x y (b, o, len)
  · -- a byte of the location is the resource's, which has no constraint now
    obtain ⟨rfl, h1, h2⟩ := hc
    have hn : r.heap (b, y) ≠ none := hown y h1 h2
    cases e : r.heap (b, y) with
    | none => exact absurd e hn
    | some fc0 =>
      simp only [FHeap.union_apply, Res.untag, e, Option.map_some, Option.some_or,
        Option.some.injEq] at hl
      subst hl; trivial
  · have := htag x y
    rw [if_neg hc] at this
    exact TagSat.mono this (hu.heap.whole.2 (x, y) fc hl)

/-- The bytes of `up` say nothing of tags. -/
theorem up_untag {P : Assn} {r : Res} (h : up P r) : up P r.untag := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, h2, h3⟩
  rwa [show r.untag.heap.erase = r.heap.erase by
    funext l; simp only [FHeap.erase, Res.untag]; cases r.heap l <;> rfl]

theorem Res.untag_untag (r : Res) : r.untag.untag = r.untag := by
  refine congrArg (fun x : FHeap => (⟨x, r.know, r.gh⟩ : Res)) (funext fun l => ?_)
  show ((r.heap l).map _).map _ = (r.heap l).map _
  cases r.heap l <;> rfl

/-- A resource without bytes has no tag constraint. -/
theorem Res.untag_empty {r : Res} (h : r.heap = FHeap.empty) : r.untag = r := by
  rw [res_eta r, h]; rfl

theorem Res.untag_rsum (a b : Res) : (rsum a b).untag = rsum a.untag b.untag := by
  refine congrArg (fun x : FHeap => (⟨x, a.know.union b.know, a.gh.add b.gh⟩ : Res))
    (funext fun l => ?_)
  show ((a.heap l).or (b.heap l)).map _ = ((a.heap l).map _).or ((b.heap l).map _)
  cases a.heap l <;> rfl

/-- A separating conjunction of assertions that say nothing of tags says nothing of them. -/
theorem sep_untag {P Q : FAssn} {r : Res} (hP : ∀ r, P r → P r.untag) (hQ : ∀ r, Q r → Q r.untag)
    (h : (P ⋆ Q) r) : (P ⋆ Q) r.untag := by
  obtain ⟨a, b, hd, rfl, ha, hb⟩ := h
  refine ⟨a.untag, b.untag, fun l => ?_, Res.untag_rsum a b, hP a ha, hQ b hb⟩
  rcases hd l with e | e
  · exact .inl (by simp [Res.untag, e])
  · exact .inr (by simp [Res.untag, e])

/-- The running thread's part without its tag constraints is as good a part. -/
theorem FOwned.untag {own : ThreadId → Res} {rO : Res} {m : Mem} {t : ThreadId}
    (ho : FOwned own rO m) (hc : m.current = t) (ht : t < m.threads.size) :
    FOwned (upd own t (own t).untag) rO m := by
  obtain ⟨rR, hR, hRO, hh⟩ := ho.part ht
  exact ho.step hc ht hR hRO hh.untag
    ⟨by rw [hc, ho.csize]; exact ht, ho.conc.1, ho.conc.2.1⟩
    (owns_step hh (hc ▸ ho.owns t ht) (FStepIn.refl (hR := Heap.empty) _ _)
      (Mem.NoRevive.of_blocks rfl).revivesOwned hh.untag) (.refl _ _) (ho.noCur.1 t)

/-- A summand of a resource without tag constraints has none. -/
theorem Res.untag_left {a b : Res} (h : (rsum a b).untag = rsum a b) : a.untag = a := by
  refine congrArg (fun x : FHeap => (⟨x, a.know, a.gh⟩ : Res)) (funext fun l => ?_)
  have := congrFun (congrArg Res.heap h) l
  simp only [Res.untag, FHeap.union_apply] at this
  show (a.heap l).map _ = a.heap l
  cases e : a.heap l with
  | none => rfl
  | some fc => rw [e] at this; simpa using this

section Load

variable {n : Nat} {p : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte} {v : BitVec n}
  {r₀ : Res}

/-- **An atomic load at plain owned bytes** (choice 0), of any width and order: it does not throw,
reads the bytes' value and leaves the bytes. -/
theorem FTTriple.atomicLoad_own (ord : AtomicOrder) {al : Nat} (hn : intSize n = bs.size)
    (h0 : 0 < bs.size) (hal : (A + p.off.toNat) % al = 0) (hK : K ≠ .constGlobal)
    (hv : intOfBytes n bs = pure v) (hp : up (bytesAt p A S K bs) r₀) :
    FTTriple (· = r₀) (Zig.atomicLoadAt (n := n) 0 ord al p)
      (fun w => ⟪w = v⟫ ⋆ (· = r₀.untag)) := by
  rintro m r rF hh rfl hcs ho
  obtain ⟨hc, hwf, hld⟩ := hcs
  have hu := hh.untag
  have hab := abytesAt_untag hp
  have hou : m.OwnsRes m.current r.untag := owns_step hh ho (FStepIn.refl (hR := Heap.empty) _ _)
    (Mem.NoRevive.of_blocks rfl).revivesOwned hu
  obtain ⟨b, blk, hacc, hblk, hKn, hx⟩ := hh.bytesAt_access hp (k := 0) (al := al) h0 (by omega)
    (by simpa using hal)
  have hacc : m.access p bs.size al = pure (b, blk, p.off.toNat) := by simpa [Ptr.add] using hacc
  have hacc' : m.access p (intSize n) al = pure (b, blk, p.off.toNat) := by rw [hn]; exact hacc
  have hpb := (access_eq hacc).1
  have hKb : blk.kind ≠ .constGlobal := norm_ne_constGlobal hKn hK
  have hmine : ∀ x, p.off.toNat ≤ x → x < p.off.toNat + bs.size → r.heap (b, x) ≠ none :=
    fun x h1 h2 e => abytesAt_mine hab hpb x h1 h2 (by simp [FHeap.erase, Res.untag, e])
  have hcur : ∀ m₀ : Mem, m₀.blocks = m.blocks → curBytes m₀ b p.off.toNat bs.size = bs := by
    intro m₀ e
    simp only [curBytes, e, hblk, Option.map_some, Option.getD_some]
    simpa using hx
  have hlocok := locIdx_noErr_word hab rfl hc hou hpb .atomicRead
  have hnr : NoRace m b p.off.toNat (intSize n) .atomicRead := hou.1.noRace fun x h1 h2 =>
    abytesAt_excl hab hpb x h1 (by rwa [hn] at h2)
  -- A successful preparation reads the newest message, which has the owned bytes.
  have hnewest : ∀ li m₁, ((locIdx b p.off.toNat (intSize n)).run
      (m.recordAt b p.off.toNat (intSize n) .atomicRead)).run = some (.ok (li, m₁)) →
      (loadOpts m₁ li ord false)[0]? = some ((m₁.atomics[li]!).msgs.size - 1) ∧
      ((m₁.atomics[li]!).msgs[(m₁.atomics[li]!).msgs.size - 1]!).bytes = bs ∧
      (∃ a sn next, m₁ = { m.recordAt b p.off.toNat bs.size .atomicRead with
        atomics := a, seen := sn, nextMsg := next }) ∧
      ¬ (m₁.atomics[li]!).In rF.owned ∧ ShapesWF (shapes m₁) ∧
      ∀ b' x, if Covers b' x (b, p.off.toNat, bs.size)
        then tagOf (shapes m₁) b' x = some (p.off.toNat, bs.size)
        else tagOf (shapes m₁) b' x = none ∨ tagOf (shapes m₁) b' x = tagOf (shapes m) b' x := by
    intro li m₁ hl
    rw [hn] at hl
    obtain ⟨hupd, hli, hb, ho, hpos, hlast, hwf₁, htag⟩ :=
      locIdx_post (m := m.recordAt b p.off.toNat bs.size .atomicRead) hwf h0
        (by rw [hcur (m.recordAt b p.off.toNat bs.size .atomicRead) rfl]) hl
    exact ⟨loadOpts_newest hpos, by
        rw [lastBytes_eq hpos, hlast, hcur (m.recordAt b p.off.toNat bs.size .atomicRead) rfl],
      hupd, loc_not_in hwf₁ hli hb ho (frame_off hu hab rfl hpb _ (Nat.le_refl _) (by omega)),
      hwf₁, htag⟩
  match hrun : ((Zig.atomicLoadAt (n := n) 0 ord al p).run m).run with
  | none => trivial
  | some (.error e) =>
    refine absurd hrun (atomicLoadAt_noErr (fun e' => ?_) (fun li opts m₁ hp => ?_) e)
    · exact loadPrep_noErr (by simpa using hacc') hnr
        (fun e'' => by rw [hn]; exact hlocok e'') e'
    · obtain ⟨b', blk', o', ha', -, hl, rfl⟩ := loadPrep_ok hp
      simp only [Bool.false_eq_true, ↓reduceIte] at ha'
      obtain ⟨rfl, rfl, rfl⟩ := access_inj (hacc'.symm.trans ha')
      obtain ⟨hz, hbytes, -⟩ := hnewest li m₁ hl
      exact ⟨_, hz, v, by rw [hbytes, hv]; rfl⟩
  | some (.ok (w, m')) =>
    obtain ⟨b', blk', o', li, m₁, pos, ha', -, hl, hpos, hw, hm'⟩ := atomicLoadAt_ok hrun
    obtain ⟨rfl, rfl, rfl⟩ := access_inj (hacc'.symm.trans ha')
    obtain ⟨hz, hbytes, ⟨a, sn, next, hm₁⟩, hnot, hwf₁, htag⟩ := hnewest li m₁ hl
    rw [hz] at hpos; cases hpos
    have hwv : w = v := by
      rw [hbytes, hv] at hw
      simpa [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] using hw.symm
    subst hm'
    have hblocks : (loadM m₁ li ord
        ((m₁.atomics[li]!).msgs[(m₁.atomics[li]!).msgs.size - 1]!)).blocks = m.blocks := by
      unfold loadM acqM observeM; split <;> simp [hm₁, Mem.recordAt]
    have hshapes : shapes (loadM m₁ li ord
        ((m₁.atomics[li]!).msgs[(m₁.atomics[li]!).msgs.size - 1]!)) = shapes m₁ := by
      unfold loadM acqM observeM; split <;> rfl
    have hh' := hh.untag_of hmine hblocks (fun b' x => by rw [hshapes]; exact htag b' x)
      (kmono_of_blocks hblocks (by
        unfold Mem.Aux loadM acqM observeM; split <;> simp [hm₁, Mem.recordAt]) (by
        unfold loadM acqM observeM; split <;> simp [hm₁, Mem.recordAt]))
    have hs0 := FStepIn.recordAt (hR := Heap.empty) (kind := .atomicRead) hc hu.erase_disj_owned
      (fun x h1 h2 => abytesAt_mine hab hpb x h1 h2) (Array.getElem?_eq_some_iff.mp hblk).1
      fun h => absurd h (by decide)
    have hs1 := FStepIn.locIdx (hR := Heap.empty) h0 (frame_off hu hab rfl hpb)
      (word_inBlock hu hab rfl hpb (m.recordAt b p.off.toNat bs.size .atomicRead) rfl h0)
      (by rw [hn] at hl; exact hl)
    have hst := hs0.trans (hs1.trans (FStepIn.loadM ((hs0.trans hs1).cur hc) ord
      ((m₁.atomics[li]!).msgs[(m₁.atomics[li]!).msgs.size - 1]!) hnot))
    exact ⟨r.untag, hh', sep_lift.mpr ⟨hwv, rfl⟩,
      ⟨hst.cur hc, by rw [hshapes]; exact hwf₁, LDMono.of_blocks hblocks hld⟩,
      owns_step hh ho hst (Mem.NoRevive.of_blocks hblocks).revivesOwned hh', hst.reads⟩

end Load

section Word

variable {p : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte} {v : BitVec 32}
  (hs : bs.size = 4) (hal : (A + p.off.toNat) % 4 = 0) (hK : K ≠ .constGlobal)

include hs hal

/-- The access of a word at owned bytes. -/
theorem Holds.access_word {m : Mem} {r rF : Res} (hh : Holds m r rF)
    (hp : up (bytesAt p A S K bs) r) : ∃ b blk, m.access p 4 4 = pure (b, blk, p.off.toNat) ∧
      blk.kind.norm = K.norm ∧ curBytes m b p.off.toNat 4 = bs := by
  obtain ⟨b, blk, h, hb, hk, hx⟩ := hh.bytesAt_access hp (k := 0) (n := 4) (al := 4) (by decide)
    (by omega) (by simpa using hal)
  refine ⟨b, blk, by simpa [Ptr.add] using h, hk, ?_⟩
  simp only [curBytes, hb, Option.map_some, Option.getD_some]
  simpa [← hs] using hx

include hK

/-- **The kernel's compare at plain owned bytes** that hold a `u32`: it does not throw, reads the
value and leaves the bytes. -/
theorem FTTriple.futexWord_own {r₀ : Res} (hv : intOfBytes 32 bs = pure v)
    (hp : up (bytesAt p A S K bs) r₀) :
    FTTriple (· = r₀) (Os.futexWord p) (fun w => ⟪w = v⟫ ⋆ (· = r₀.untag)) := by
  have hl := FTTriple.atomicLoad_own (S := S) .relaxed (hs.symm ▸ rfl) (by omega) hal hK hv hp
  intro m r rF hh hr hcs ho
  have hx := hl m r rF hh hr hcs ho
  match hrun : ((Os.futexWord p).run m).run with
  | none => trivial
  | some (.error e) =>
    unfold Os.futexWord at hrun
    rcases MemM.bind_err hrun with h | ⟨w, M, hr, h⟩
    · rw [h] at hx; exact hx
    · rw [hr] at hx
      obtain ⟨r', hh', hq, -⟩ := hx
      obtain rfl := (sep_lift.mp hq).2
      obtain ⟨b, blk, ha, -⟩ := hh'.access_word hs hal (up_untag hp)
      simp [zig_unfold, ExceptT.run, ha] at h
  | some (.ok (w, m')) =>
    obtain ⟨M, b, blk, o, hr, ha, rfl⟩ := Os.futexWord_ok hrun
    rw [hr] at hx
    obtain ⟨r', hh', hq, hcM, hoM, hst⟩ := hx
    obtain rfl := (sep_lift.mp hq).2
    obtain ⟨b', blk', h', -⟩ := hh'.access_word hs hal (up_untag hp)
    obtain ⟨rfl, rfl, rfl⟩ := access_inj (h'.symm.trans ha)
    have hpb := (access_eq ha).1
    have hoff : ∀ x, p.off.toNat ≤ x → x < p.off.toNat + 4 → rF.owned (b, x) = none :=
      fun x h1 h2 => frame_off hh'.untag (abytesAt_untag (up_untag hp)) hs hpb x h1 h2
    have hhK := Holds.congrMem (m := M) (m' := M.kernelCompare b p.off.toNat) rfl rfl hh'
      (MemAuth.Keep.of_aux rfl ⟨rfl, rfl, rfl, rfl⟩ rfl)
    have hsk := FStepIn.kernelCompare (m := M) (hR := Heap.empty) hoff
    exact ⟨_, hhK, hq, ⟨hcM.1, hcM.2.1, LDMono.of_blocks rfl hcM.2.2⟩,
      owns_step hh' hoM hsk (Mem.NoRevive.of_blocks rfl).revivesOwned hhK, hst.trans hsk.reads⟩

/-- **The kernel's compare at a word of the thread's part** `c`, next to anything in it, in a
protocol whose parts own the memory (`FOwned`): it ends in no error but the model's stack limit
(premise STK-01), the parts stay, and it touches no cell of the rest `rO`. The word has no tag
constraint (`c.untag = c`). -/
theorem FOwned.futexWord {own : ThreadId → Res} {rO c x : Res} {R : FAssn} {m : Mem} {t : ThreadId}
    (hv : intOfBytes 32 bs = pure v) (ho : FOwned own rO m) (hc : m.current = t)
    (ht : t < m.threads.size) (hown : own t = rsum c x) (hd : FHeap.Disjoint c.heap x.heap)
    (hp : (up (bytesAt p A S K bs) ⋆ R) c) (hu : c.untag = c) :
    match ((Os.futexWord p).run m).run with
    | none => True
    | some (.error e) => e = .stackOverflow
    | some (.ok (_, m')) => FOwned own rO m' ∧ ∃ hF, FStepIn (rO.heap.erase ∪ hF) m m' := by
  obtain ⟨r₁, r₂, hd₁, rfl, hp₁, -⟩ := hp
  have hu₁ := Res.untag_left hu
  have hf := ((FTTriple.futexWord_own hs hal hK hv hp₁).frame (R := (· = rsum r₂ x)))
  have hd₂ := FHeap.disjoint_union_left.mp hd
  have h := ho.run hf hc ht (show _ from ⟨r₁, rsum r₂ x,
    FHeap.disjoint_union_right.mpr ⟨hd₁, hd₂.1⟩, by rw [hown]; exact rsum_assoc, rfl, rfl⟩)
  match hr : ((Os.futexWord p).run m).run with
  | none => trivial
  | some (.error e) => rw [hr] at h; exact h
  | some (.ok (w, m')) =>
    rw [hr] at h
    obtain ⟨r', hF, ho', ⟨_, _, -, rfl, hq, rfl⟩, hs⟩ := h
    obtain rfl := (sep_lift.mp hq).2
    rw [hu₁] at ho'
    have e : rsum r₁ (rsum r₂ x) = own t := by rw [hown]; exact rsum_assoc.symm
    exact ⟨(show upd own t (rsum r₁ (rsum r₂ x)) = own by rw [e, upd_same]) ▸ ho', hF, hs⟩

end Word

end Zig
