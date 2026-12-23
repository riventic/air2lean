import ZigLean.Sep.Thread.ThreadOwned

/-!
# The protocol's rest: shared words, and resources that move between it and a part

`FOwned own rO m` (`ZigLean/Sep/Thread/ThreadOwned.lean`) keeps the resources that no thread holds
in the protocol's rest `rO`. Three kinds of steps change the rest (`docs/sep-threads.md` §The
threads' parts):

- **A step at shared bytes** (`RestStep W m m'`, `FOwned.restStep`): a sync object's atomic
  word, which no thread owns, is written by the object's code (a lock's `cmpxchg`, a shared
  counter's RMW). Its bytes `W` are in the rest as the memory's cells (`cellsAt W m`), without a
  tag constraint; a step that changes only them, records accesses only to them and adds at most
  locations over them keeps every part and the rest of the rest. The step lemma of each sync object
  (a lock's `LockWord.Step`, `ZigLean/Sep/Sync/Lock.lean`) shows that it is such a step.
- **A resource moves** between the rest and a thread's part: `FOwned.take` (a lock's acquire: the
  thread's clock owns the resource's bytes) and `FOwned.give` (a release).
- **A recorded access of the current thread to bytes that no part has** (`FOwned.recordRest`: a
  read of a read-shared buffer, a futex wait's compare at a shared word).
-/

namespace Zig
section

open FAssn Conc Proto

/-- The memory's cells at the bytes `W`, without tag constraints, as a resource of the rest. -/
def cellsAt (W : Loc → Prop) [DecidablePred W] (m : Mem) : Res :=
  ⟨fun l => if W l then (m.heap l).map fun c => ⟨c, none⟩ else none, Know.none, Ghost.unit⟩

/-- The cells hold no share: outside `W` they own nothing. -/
theorem cellsAt_owned_none {W : Loc → Prop} [DecidablePred W] {m : Mem} {l : Loc} (h : ¬ W l) :
    (cellsAt W m).owned l = none := by
  simp only [Res.owned, cellsAt, if_neg h, Option.map_none, Option.none_or]
  exact congrArg (Option.map _) (SCell.cell_eq_none SCell.empty_zero)

theorem cellsAt_none {W : Loc → Prop} [DecidablePred W] {m : Mem} {l : Loc} (h : ¬ W l) :
    (cellsAt W m).heap l = none := by
  simp [cellsAt, h]

theorem cellsAt_of {W : Loc → Prop} [DecidablePred W] {m : Mem} {l : Loc} (h : W l) :
    (cellsAt W m).heap l = (m.heap l).map fun c => ⟨c, none⟩ := by
  simp [cellsAt, h]

theorem cellsAt_some {W : Loc → Prop} [DecidablePred W] {m : Mem} {l : Loc} (h : W l)
    (hl : m.heap l ≠ none) : (cellsAt W m).heap l ≠ none := by
  rw [cellsAt_of h]
  cases e : m.heap l with
  | none => exact absurd e hl
  | some c => simp

/-- The cells at either of two sets of bytes are the cells at each. -/
theorem cellsAt_or {P Q : Loc → Prop} [DecidablePred P] [DecidablePred Q] (m : Mem) :
    cellsAt (fun l => P l ∨ Q l) m = rsum (cellsAt P m) (cellsAt Q m) := by
  simp only [cellsAt, rsum, Res.mk.injEq, Know.none_union, Ghost.unit_add, and_true]
  funext l
  by_cases hp : P l <;> by_cases hq : Q l <;> simp [FHeap.union_apply, hp, hq]

/-- The rest beside the cells is determined by its sum with them, when it has none of their
places. -/
theorem cellsAt_cancel {W : Loc → Prop} [DecidablePred W] {m : Mem} {a b : Res}
    (h : rsum (cellsAt W m) a = rsum (cellsAt W m) b)
    (ha : ∀ l, W l → a.heap l = none) (hb : ∀ l, W l → b.heap l = none) : a = b := by
  obtain ⟨ah, ak, ag⟩ := a
  obtain ⟨bh, bk, bg⟩ := b
  simp only [rsum, cellsAt, Res.mk.injEq, Know.none_union, Ghost.unit_add] at h ha hb
  obtain ⟨hh, rfl, rfl⟩ := h
  have : ah = bh := funext fun l => by
    by_cases hl : W l
    · rw [ha l hl, hb l hl]
    · simpa [FHeap.union_apply, hl] using congrFun hh l
  rw [this]

/-- A step that changes only the bytes `W`, which stay live, and records accesses only to them
(module doc). -/
structure RestStep (W : Loc → Prop) (m m' : Mem) : Prop where
  threads : m'.threads = m.threads
  csize : m'.clocks.size = m.clocks.size
  clocks : ∀ u : Nat, VClock.le (m.clocks[u]!) (m'.clocks[u]!) = true
  bsize : m'.blocks.size = m.blocks.size
  heap : ∀ l, ¬ W l → m'.heap l = m.heap l
  live : ∀ l, W l → m'.heap l ≠ none
  kn : KMono m m'
  ext : KeepsExt m m'
  layout : m.LiveLayout → m'.LiveLayout
  tag : ∀ b x, ¬ W (b, x) → tagOf (shapes m') b x = tagOf (shapes m) b x
  wf : ShapesWF (shapes m) → ShapesWF (shapes m')
  fp : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨
    ((∀ x, e.off ≤ x → x < e.off + e.len → W (e.block, x)) ∧ e.block < m.blocks.size)
  /-- The counter cell's authority stays (`MemAuth.Keep`: no stack push, no step), up to the
  current thread (the step may resume another thread; no part holds `cur`, `FOwned.noCur`). -/
  auth : MemAuth.Keep m { m' with current := m.current }
  /-- The messages stay covered (`Mem.MsgCov`). -/
  cov : m.MsgCov → m'.MsgCov

namespace RestStep

/-- The step does not read which threads are on the SC order, nor the compared futex words. -/
theorem kernelCompare {W : Loc → Prop} {m m' : Mem} {b : BlockId} {o : Nat} (h : RestStep W m m') :
    RestStep W m (m'.kernelCompare b o) :=
  ⟨h.threads, h.csize, h.clocks, h.bsize, h.heap, h.live, h.kn, h.ext, h.layout, h.tag, h.wf, h.fp,
    ⟨fun c hc => (h.auth.stack c hc).keep_shape rfl rfl rfl
      fun _ blk hb => ⟨blk, hb, rfl, rfl, rfl, rfl⟩, h.auth.ticks, h.auth.noStack, h.auth.current,
      h.auth.env⟩, h.cov⟩

/-- Resource preservation composes across successive steps at the same shared bytes. -/
theorem trans {W : Loc → Prop} {m m₁ m' : Mem} (h₁ : RestStep W m m₁)
    (h₂ : RestStep W m₁ m') : RestStep W m m' := by
  refine ⟨h₂.threads.trans h₁.threads, h₂.csize.trans h₁.csize,
    fun u => VClock.le_trans (h₁.clocks u) (h₂.clocks u), h₂.bsize.trans h₁.bsize,
    fun l hl => (h₂.heap l hl).trans (h₁.heap l hl), h₂.live, h₁.kn.trans h₂.kn,
    h₁.ext.trans h₂.ext, fun h => h₂.layout (h₁.layout h),
    fun b x hx => (h₂.tag b x hx).trans (h₁.tag b x hx), fun h => h₂.wf (h₁.wf h),
    fun e he => ?_, ?_,
    fun h => h₂.cov (h₁.cov h)⟩
  · rcases h₂.fp e he with he | ⟨hw, hb⟩
    · exact h₁.fp e he
    · exact .inr ⟨hw, by rw [h₁.bsize] at hb; exact hb⟩
  · refine ⟨fun c hc => ?_, h₂.auth.ticks.trans h₁.auth.ticks,
      fun h => h₂.auth.noStack (h₁.auth.noStack h), rfl, h₂.auth.env.trans h₁.auth.env⟩
    have hmid : StackAuth m₁ c := (h₁.auth.stack c hc).keep_shape rfl rfl rfl
      fun _ blk hb => ⟨blk, hb, rfl, rfl, rfl, rfl⟩
    exact (h₂.auth.stack c hmid).keep_shape rfl rfl rfl
      fun _ blk hb => ⟨blk, hb, rfl, rfl, rfl, rfl⟩

/-- A native thread step that leaves blocks intact preserves the resource rest when its
location layout and new accesses are confined to the shared bytes. -/
theorem of_blocks {W : Loc → Prop} {m m' : Mem} {hF : Heap} (hs : FStepIn hF m m')
    (hb : m'.blocks = m.blocks) (ha : m.Aux m')
    (hlive : ∀ l, W l → m.heap l ≠ none)
    (htag : ∀ b x, ¬ W (b, x) → tagOf (shapes m') b x = tagOf (shapes m) b x)
    (hwf : ShapesWF (shapes m) → ShapesWF (shapes m'))
    (hfp : ∀ e ∈ m'.footprint, e ∈ m.footprint ∨
      ((∀ x, e.off ≤ x → x < e.off + e.len → W (e.block, x)) ∧ e.block < m.blocks.size)) :
    RestStep W m m' :=
  ⟨hs.threads, hs.size, hs.clock, by rw [hb], fun l _ => by simp only [Mem.heap, hb],
    fun l hl => by simpa only [Mem.heap, hb] using hlive l hl,
    KMono.of_blocks hb, KeepsExt.of_blocks hb, LDMono.of_blocks hb, htag, hwf, hfp,
    MemAuth.Keep.of_aux (m' := {m' with current := m.current}) hb ha rfl, hs.msgCov⟩

/-- A step at the shared bytes `W` keeps a thread's ownership of bytes off `W`. -/
theorem owns {W : Loc → Prop} {m m' : Mem} {u : ThreadId} {h : Heap} (hs : RestStep W m m')
    (ho : m.Owns u h) (hoff : ∀ l, W l → h l = none) : m'.Owns u h := by
  intro e he htc
  rcases hs.fp e he with h' | ⟨hw, hb⟩
  · exact VClock.le_trans (ho e h' (htc.imp id fun h' => by rw [← hs.bsize]; exact h'))
      (hs.clocks u)
  · rcases htc with ⟨x, h1, h2, h3⟩ | hbe
    · exact absurd (hoff _ (hw x h1 h2)) h3
    · rw [hs.bsize] at hbe; exact absurd hb (Nat.not_lt.mpr hbe)

/-- A step at the shared bytes `W` keeps a thread's read ownership of bytes off `W`. -/
theorem ownsR {W : Loc → Prop} {m m' : Mem} {u : ThreadId} {h : Heap} (hs : RestStep W m m')
    (ho : m.OwnsR u h) (hoff : ∀ l, W l → h l = none) : m'.OwnsR u h := by
  intro e he hwr htc
  rcases hs.fp e he with h' | ⟨hw, hb⟩
  · exact VClock.le_trans (ho e h' hwr (htc.imp id fun h' => by rw [← hs.bsize]; exact h'))
      (hs.clocks u)
  · rcases htc with ⟨x, h1, h2, h3⟩ | hbe
    · exact absurd (hoff _ (hw x h1 h2)) h3
    · rw [hs.bsize] at hbe; exact absurd hb (Nat.not_lt.mpr hbe)

/-- A step at the shared bytes `W` keeps a thread's ownership of a resource that owns nothing on
`W`. -/
theorem ownsRes {W : Loc → Prop} {m m' : Mem} {u : ThreadId} {r : Res} (hs : RestStep W m m')
    (ho : m.OwnsRes u r) (hoff : ∀ l, W l → r.owned l = none) : m'.OwnsRes u r :=
  ⟨hs.owns ho.1 fun l hl => Classical.byContradiction fun hn => Res.owned_of_excl hn (hoff l hl),
    hs.ownsR ho.2 fun l hl =>
      Classical.byContradiction fun hn => Res.owned_of_shared hn (hoff l hl)⟩

end RestStep

/-- A rest-only step that acquires the publication clock owns the drained region when
each old access was covered by that publication or by this caller's own clock.
The future-block disjunct is retained exactly as in `Mem.OwnsC`. -/
theorem RestStep.owns_of_acquire {A : Loc → Prop} {m m' : Mem} {t : ThreadId}
    {h : Heap} {c : VClock} (hs : RestStep A m m')
    (hoff : ∀ l, A l → h l = none)
    (hacq : VClock.le c (m'.clocks[t]!) = true)
    (hbefore : ∀ e ∈ m.footprint, (e.Touches h ∨ m.blocks.size ≤ e.block) →
      VClock.le e.clock c = true ∨ VClock.le e.clock (m.clocks[t]!) = true) :
    m'.Owns t h := by
  intro e he htouch
  rcases hs.fp e he with he | ⟨hA, hb⟩
  · rcases hbefore e he (htouch.imp id (fun h => by rw [← hs.bsize]; exact h)) with hp | ht
    · exact VClock.le_trans hp hacq
    · exact VClock.le_trans ht (hs.clocks t)
  · rcases htouch with ⟨x, h1, h2, h3⟩ | hf
    · exact (h3 (hoff (e.block, x) (hA x h1 h2))).elim
    · rw [hs.bsize] at hf
      exact (Nat.not_lt_of_ge hf hb).elim

namespace FOwned

variable {own : ThreadId → Res} {rO Y : Res} {m m' : Mem} {t : ThreadId}

/-- A part has no byte of the rest. -/
theorem part_off (ho : FOwned own rO m) {u : ThreadId} (hu : u < m.threads.size) {l : Loc}
    (hl : rO.heap l ≠ none) : (own u).heap l = none := by
  obtain ⟨rR, -, -, hh⟩ := ho.part hu
  rcases hh.disj l with e | e
  · exact e
  · simp only [FHeap.union_apply, Option.or_eq_none_iff] at e; exact absurd e.2 hl

/-- A part owns nothing (no byte, no share) where the rest has a byte. -/
theorem part_off_owned (ho : FOwned own rO m) {u : ThreadId} (hu : u < m.threads.size) {l : Loc}
    (hl : rO.heap l ≠ none) : (own u).owned l = none := by
  obtain ⟨rR, -, -, hh⟩ := ho.part hu
  exact hh.swap.frame_not_owned (by
    simp only [FHeap.union_apply]; intro e; exact hl (Option.or_eq_none_iff.mp e).2)

/-- **No share reads a byte the rest holds as a cell** (the cells and the shares are apart,
`Holds.not_pos_of_heap`). -/
theorem rest_noShare (ho : FOwned own rO m) {l : Loc} (hl : rO.heap l ≠ none) :
    ¬ (rO.gh.share l).Pos := fun hp => by
  obtain ⟨rT, -, hh⟩ := ho.holds
  exact hh.not_pos_of_heap (by
      simp only [FHeap.union_apply]; intro e; exact hl (Option.or_eq_none_iff.mp e).2)
    (by rw [Ghost.add_share]; exact SCell.pos_add_iff.mpr (.inr hp))

/-- The threads' parts together have no byte of the rest. -/
theorem parts_off {rT : Res} (hh : Holds m rT rO) {l : Loc} (hl : rO.heap l ≠ none) :
    rT.heap l = none :=
  (hh.disj l).resolve_right hl

/-- **A step at the shared bytes `W`** keeps the parts and the rest `Y`, which has no byte of
`W`; the rest's cells at `W` are the new memory's. -/
theorem restStep {W : Loc → Prop} [DecidablePred W] (ho : FOwned own (rsum (cellsAt W m) Y) m)
    (hs : RestStep W m m') (hW : ∀ l, W l → m.heap l ≠ none) (hY : ∀ l, W l → Y.heap l = none) :
    FOwned own (rsum (cellsAt W m') Y) m' := by
  obtain ⟨rT, hsep, hh⟩ := ho.holds
  -- the parts have no byte of `W`
  have hTW : ∀ l, W l → rT.heap l = none := fun l hl =>
    parts_off hh (by simp only [FHeap.union_apply]; rw [cellsAt_of hl]
                     cases e : m.heap l with
                     | none => exact absurd e (hW l hl)
                     | some c => simp)
  have hunion : ∀ l, ¬ W l → (rT.heap ∪ (cellsAt W m').heap ∪ Y.heap) l =
      (rT.heap ∪ (cellsAt W m).heap ∪ Y.heap) l := fun l hl => by
    simp [cellsAt_none hl]
  have hshapes := hs.tag
  -- the shares (the rest's cells carry none); none is on `W`, whose bytes are the rest's
  have hm : SMatch m (rT.heap ∪ (rsum (cellsAt W m) Y).heap)
      (rT.gh.add (rsum (cellsAt W m') Y).gh).share := hh.heap
  have hSW : ∀ l, W l → SCells (rT.gh.add (rsum (cellsAt W m') Y).gh).share l = none :=
    fun l hl => (hm.apart l).resolve_left (by
      simp only [FHeap.union_apply, rsum, cellsAt_of hl]
      cases e : m.heap l with
      | none => exact absurd e (hW l hl)
      | some c => simp)
  refine ⟨⟨rT, by rw [hs.threads]; exact hsep, ⟨fun l => ?_,
    ⟨⟨fun l => ?_, fun l fc hfc => ?_⟩, fun l => ?_, hm.total⟩,
    hh.know.trans hs.kn, ?_, ?_⟩⟩, fun u hu => ?_, fun u hu => ho.outside u (hs.threads ▸ hu),
    by rw [hs.csize, hs.threads]; exact ho.csize, ⟨hs.wf ho.conc.1, hs.layout ho.conc.2.1,
    hs.cov ho.conc.2.2⟩, ho.noCur.1, Res.noCur_rsum (fun _ => rfl) ho.noCur.2.right⟩
  · -- disjointness
    by_cases hl : W l
    · exact .inl (hTW l hl)
    · rcases hh.disj l with e | e
      · exact .inl e
      · right; simp only [FHeap.union_apply, Option.or_eq_none_iff] at e ⊢
        exact ⟨cellsAt_none hl, e.2⟩
  · -- the cells
    by_cases hl : W l
    · simp only [FHeap.union_apply, rsum, hTW l hl, hY l hl, cellsAt_of hl, hSW l hl,
        Option.none_or, Option.or_none]
      cases m'.heap l <;> rfl
    · rw [hs.heap l hl]
      have := hm.whole.1 l
      simp only [FHeap.union_apply, cellsAt_none (m := m) hl, cellsAt_none (m := m') hl, Option.none_or] at this ⊢
      exact this
  · -- the tags
    obtain ⟨b, x⟩ := l
    by_cases hl : W (b, x)
    · simp only [FHeap.union_apply, rsum, hTW _ hl, hY _ hl, cellsAt_of hl, hSW _ hl,
        Option.none_or, Option.or_none, Option.map_eq_some_iff] at hfc
      obtain ⟨c, -, rfl⟩ := hfc
      trivial
    · have := hm.whole.2 (b, x) fc (by
        simpa only [FHeap.union_apply, cellsAt_none (m := m) hl, cellsAt_none (m := m') hl, Option.none_or] using hfc)
      unfold TagSat at this ⊢; rw [hshapes b x hl]; exact this
  · -- no share on `W` or on a byte of the parts and the rest
    by_cases hl : W l
    · exact .inr (hSW l hl)
    · rcases hm.apart l with e | e
      · left
        simp only [FHeap.union_apply, cellsAt_none (m := m) hl, cellsAt_none (m := m') hl, Option.none_or] at e ⊢; exact e
      · exact .inr e
  · -- the rest's knowledge
    exact (Know.Sub.union (Know.sub_none _) hh.knowF.right).trans hs.kn
  · have hg := hh.ghost.keep (m' := { m' with current := m.current }) hs.ext
      (Nat.le_of_eq hs.bsize.symm) hs.auth
    exact ⟨hg.1, hg.2.1, hg.2.2.1, hg.2.2.2.stop (ho.holds_noCur hsep) m'.current⟩
  · -- the clocks of the parts
    rw [hs.threads] at hu
    exact hs.ownsRes (ho.owns u hu) fun l hl => ho.part_off_owned hu (by
      simp only [FHeap.union_apply]; rw [cellsAt_of hl]
      cases e' : m.heap l with
      | none => exact absurd e' (hW _ hl)
      | some c => simp)

/-- **Take**: thread `t` takes the resource `rA` of the rest `rsum rA Y`; it owns its new part
(`Mem.OwnsRes`: a lock's acquire, with `Mem.OwnsRes.addOwns` when its clock owns `rA`'s bytes, or
`Mem.OwnsRes.gather` without gathering a share). -/
theorem take {rA : Res} (ho : FOwned own (rsum rA Y) m) (ht : t < m.threads.size)
    (hdA : FHeap.Disjoint rA.heap Y.heap) (hown : m.OwnsRes t (rsum (own t) rA)) :
    FOwned (upd own t (rsum (own t) rA)) Y m := by
  obtain ⟨rR, hR, hRO, hh⟩ := ho.part ht
  have hd := FHeap.disjoint_union_right.mp hh.disj
  have hRA : FHeap.Disjoint rR.heap rA.heap := (FHeap.disjoint_union_right.mp hRO).1
  have hRY : FHeap.Disjoint rR.heap Y.heap := (FHeap.disjoint_union_right.mp hRO).2
  have htA : FHeap.Disjoint (own t).heap rA.heap :=
    (FHeap.disjoint_union_right.mp hd.2).1
  have htAR : FHeap.Disjoint (rsum (own t) rA).heap rR.heap :=
    FHeap.disjoint_union_left.mpr ⟨hd.1, hRA.symm⟩
  refine ⟨?_, fun u hu => ?_, fun u hu => ?_, ho.csize, ho.conc, fun u => ?_, ho.noCur.2.right⟩
  rotate_right
  · by_cases hut : u = t
    · subst hut; rw [upd_self]; exact Res.noCur_rsum (ho.noCur.1 u) ho.noCur.2.left
    · rw [upd_ne _ _ hut]; exact ho.noCur.1 u
  · refine ⟨_, parts_put ht hR htAR, ?_⟩
    -- regroup `own t ⋆ (rR ⋆ (rA ⋆ Y))` as `(own t ⋆ rA ⋆ rR) ⋆ Y`
    have h1 : Holds m (own t) (rsum rR (rsum rA Y)) := hh
    have h2 : Holds m (rsum (own t) rR) (rsum rA Y) := Holds.join hd.1 hRO h1
    have h3 : Holds m (rsum (rsum (own t) rR) rA) Y :=
      Holds.join (FHeap.disjoint_union_left.mpr ⟨htA, hRA⟩) hdA h2
    have e : rsum (rsum (own t) rR) rA = rsum (rsum (own t) rA) rR := by
      rw [rsum_assoc, rsum_comm hRA, ← rsum_assoc]
    rw [e] at h3; exact h3
  · by_cases hut : u = t
    · subst hut; rw [upd_self]; exact hown
    · rw [upd_ne _ _ hut]; exact ho.owns u hu
  · rw [upd_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le ht hu))]; exact ho.outside u hu

/-- **Ownership of a part with a read share of the rest** (a reader's acquire, `take`'s premise):
thread `t` owns `own t ⋆ sh` when `sh` holds no cell, `t` may read each of its bytes (`Mem.OwnsR`),
and the rest keeps a positive share `s` next to `sh`'s at each of them. A whole share of the sum
would leave nothing to the rest (`SCell.Whole.frame` over the memory's validity), so the sum's
exclusive bytes are `own t`'s. -/
theorem ownsShare {sh : Res} (ho : FOwned own rO m) (ht : t < m.threads.size)
    (hh : ∀ l, sh.heap l = none) (hR : m.OwnsR t sh.owned)
    (hX : ∀ l, sh.owned l ≠ none → ∃ s, rO.gh.share l = (sh.gh.share l).add s ∧ s.Pos) :
    m.OwnsRes t (rsum (own t) sh) := by
  have hot := ho.owns t ht
  obtain ⟨rR, -, -, hhd⟩ := ho.part ht
  refine ⟨hot.1.sub fun l hl => ?_, (Mem.OwnsRC.union hot.ownsR hR).sub Res.shared_rsum⟩
  rcases Res.excl_ne.mp hl with e | e
  · exact Res.excl_of_heap fun hn => e (by simp [FHeap.union_apply, hn, hh l])
  · simp only [Ghost.add_share] at e
    by_cases hs : sh.owned l ≠ none
    · obtain ⟨s, hs', hp⟩ := hX l hs
      have hv : ((((own t).gh.share l).add (sh.gh.share l)).add ((rR.gh.share l).add s)).Valid := by
        have h := hhd.heap.valid l
        simp only [Ghost.add_share, hs'] at h
        have e' : ((own t).gh.share l).add ((rR.gh.share l).add ((sh.gh.share l).add s)) =
            (((own t).gh.share l).add (sh.gh.share l)).add ((rR.gh.share l).add s) :=
          SCell.ext fun c => by simp only [SCell.add_val]; grind
        rwa [e'] at h
      exact absurd (SCell.pos_add_iff.mpr (.inr hp)) (SCell.not_pos_iff.mpr (e.frame hv))
    · have hz : (sh.gh.share l).Empty :=
        SCell.not_pos_iff.mp fun hp => hs (Res.owned_ne.mpr (.inr hp))
      rw [hz.eq, SCell.add_zero] at e
      exact Res.excl_ne.mpr (.inr e)

/-- **Give**: thread `t` gives the resource `rA` of its part `rsum a rA` to the rest (a lock's
release). -/
theorem give {a rA : Res} (ho : FOwned own Y m) (ht : t < m.threads.size)
    (hsplit : own t = rsum a rA) (hd : FHeap.Disjoint a.heap rA.heap) :
    FOwned (upd own t a) (rsum rA Y) m := by
  obtain ⟨rR, hR, hRO, hh⟩ := ho.part ht
  rw [hsplit] at hh
  have hdR := FHeap.disjoint_union_right.mp hh.disj
  have haR : FHeap.Disjoint a.heap rR.heap :=
    (FHeap.disjoint_union_left.mp hdR.1).1
  have hAR : FHeap.Disjoint rA.heap rR.heap := (FHeap.disjoint_union_left.mp hdR.1).2
  have hAY : FHeap.Disjoint rA.heap Y.heap := (FHeap.disjoint_union_left.mp hdR.2).2
  have hnt : (rsum a rA).NoCur := by have := ho.noCur.1 t; rw [hsplit] at this; exact this
  refine ⟨?_, fun u hu => ?_, fun u hu => ?_, ho.csize, ho.conc, fun u => ?_,
    Res.noCur_rsum hnt.right ho.noCur.2⟩
  rotate_right
  · by_cases hut : u = t
    · subst hut; rw [upd_self]; exact hnt.left
    · rw [upd_ne _ _ hut]; exact ho.noCur.1 u
  · refine ⟨_, parts_put ht hR haR, ?_⟩
    -- regroup `(a ⋆ rA) ⋆ (rR ⋆ Y)` as `(a ⋆ rR) ⋆ (rA ⋆ Y)`
    have h1 : Holds m (rsum (rsum a rA) rR) Y := Holds.join hdR.1 hRO hh
    have e : rsum (rsum a rA) rR = rsum (rsum a rR) rA := by
      rw [rsum_assoc, rsum_comm hAR, ← rsum_assoc]
    rw [e] at h1
    exact Holds.split (FHeap.disjoint_union_left.mpr ⟨hd, hAR.symm⟩) h1
  · by_cases hut : u = t
    · subst hut; rw [upd_self]
      have := ho.owns u hu; rw [hsplit] at this
      exact this.sepL rfl rfl
    · rw [upd_ne _ _ hut]; exact ho.owns u hu
  · rw [upd_ne _ _ (Nat.ne_of_gt (Nat.lt_of_lt_of_le ht hu))]; exact ho.outside u hu

/-- **A recorded access of the current thread `t` to bytes that no part holds exclusively**
(`Res.excl`: no cell, no whole share) keeps the parts and the rest; a write also needs that no
part holds a share of them (`Res.owned`). A read of a byte that parts hold by partial shares
keeps their read ownership (`Mem.OwnsR`: only writes are ordered). -/
theorem recordRest {b : BlockId} {off len : Nat} {kind : AccessKind} (ho : FOwned own rO m)
    (hc : m.current = t) (ht : t < m.threads.size) (hb : b < m.blocks.size)
    (hno : ∀ u < m.threads.size, ∀ x, off ≤ x → x < off + len → (own u).excl (b, x) = none)
    (hnw : kind.isWrite = true →
      ∀ u < m.threads.size, ∀ x, off ≤ x → x < off + len → (own u).owned (b, x) = none) :
    FOwned own rO (m.recordAt b off len kind) := by
  refine ⟨?_, fun u hu => ⟨fun e he htc => ?_, fun e he hw htc => ?_⟩, ho.outside,
    by simp [Mem.recordAt]; exact ho.csize,
    ⟨by simpa [shapes, Mem.recordAt] using ho.conc.1, ?_, ho.conc.2.2.recordAt⟩, ho.noCur⟩
  · obtain ⟨rT, h1, h2⟩ := ho.holds; exact ⟨rT, h1, Holds.congrMem (m := m) rfl rfl h2⟩
  · simp only [Mem.recordAt, Array.mem_push] at he
    rcases he with he | rfl
    · exact VClock.le_trans ((ho.owns u hu).1 e he htc) (recordAt_clock_le u)
    · exfalso
      rcases htc with ⟨x, h1, h2, h3⟩ | hbe
      · simp only at h1 h2 h3
        exact h3 (hno u hu x h1 h2)
      · simp only [Mem.recordAt] at hbe; exact absurd hb (Nat.not_lt.mpr hbe)
  · simp only [Mem.recordAt, Array.mem_push] at he
    rcases he with he | rfl
    · exact VClock.le_trans ((ho.owns u hu).2 e he hw htc) (recordAt_clock_le u)
    · exfalso
      rcases htc with ⟨x, h1, h2, h3⟩ | hbe
      · simp only at h1 h2 h3 hw
        exact h3 (Classical.byContradiction fun hn =>
          Res.owned_of_shared hn (hnw hw u hu x h1 h2))
      · simp only [Mem.recordAt] at hbe; exact absurd hb (Nat.not_lt.mpr hbe)
  · obtain ⟨hd, hbd⟩ := ho.conc.2.1
    exact ⟨fun b b' blk blk' hne h1 h2 => hd b b' blk blk' hne h1 h2, fun b blk h1 => hbd b blk h1⟩

/-- A rest that is the same up to `Cell.norm` (with the same tags, knowledge and ghost state). -/
theorem congrRest {rO' : Res} (ho : FOwned own rO m) (hs : FHeap.Sim rO'.heap rO.heap)
    (hk : rO'.know = rO.know) (hg : rO'.gh = rO.gh) : FOwned own rO' m :=
  ⟨let ⟨rT, h1, h2⟩ := ho.holds; ⟨rT, h1, h2.congrF hs hk hg⟩, ho.owns, ho.outside, ho.csize, ho.conc,
    ho.noCur.1, fun v => by rw [hg]; exact ho.noCur.2 v⟩

/-- A rest with the same bytes up to `Cell.norm`, whose tag constraints are the old ones or
none (a constraint can always be dropped), with the same knowledge and ghost state. -/
theorem congrRestU {rO' : Res} (ho : FOwned own rO m)
    (hn : ∀ l, (rO'.heap l).map (fun fc => fc.cell.norm) = (rO.heap l).map (fun fc => fc.cell.norm))
    (ha : ∀ l fc', rO'.heap l = some fc' → fc'.atom = none ∨ ∃ fc, rO.heap l = some fc ∧ fc.atom = fc'.atom)
    (hk : rO'.know = rO.know) (hg : rO'.gh = rO.gh) : FOwned own rO' m := by
  obtain ⟨rT, hs, hh⟩ := ho.holds
  have hnone : ∀ l, rO'.heap l = none ↔ rO.heap l = none := fun l => by
    have := hn l
    constructor
    · intro e; rw [e] at this; cases e' : rO.heap l <;> simp_all
    · intro e; rw [e] at this; cases e' : rO'.heap l <;> simp_all
  have hm : SMatch m (rT.heap ∪ rO.heap) (rT.gh.add rO'.gh).share := hh.heap.reShare (by rw [hg])
  refine ⟨⟨rT, hs, fun l => ?_, hm.of_whole ⟨fun l => ?_, fun l fc hl => ?_⟩ fun l hl => ?_,
    hh.know, hk ▸ hh.knowF, hg ▸ hh.ghost⟩, ho.owns, ho.outside, ho.csize, ho.conc,
    ho.noCur.1, fun v => by rw [hg]; exact ho.noCur.2 v⟩
  · rcases hh.disj l with e | e
    · exact .inl e
    · exact .inr ((hnone l).mpr e)
  · rw [hm.whole.1 l]
    simp only [FHeap.union_apply]
    cases e : rT.heap l with
    | some _ => rfl
    | none =>
      simp only [Option.none_or]
      cases e' : rO.heap l with
      | none => rw [(hnone l).mpr e']
      | some fc =>
        cases e'' : rO'.heap l with
        | none => exact absurd ((hnone l).mp e'') (by simp [e'])
        | some fc' => have := hn l; rw [e', e''] at this; simpa using this.symm
  · simp only [FHeap.union_apply] at hl
    cases e : rT.heap l with
    | some fc0 =>
      simp only [e, Option.some_or, Option.some.injEq] at hl; subst hl
      exact hm.whole.2 l _ (by simp [FHeap.union_apply, e])
    | none =>
      simp only [e, Option.none_or] at hl
      cases e' : rO'.heap l with
      | some fc' =>
        simp only [e', Option.some_or, Option.some.injEq] at hl; subst hl
        rcases ha l fc' e' with h0 | ⟨fc'', h', hat⟩
        · unfold TagSat; rw [h0]; trivial
        · rw [← hat]; exact hm.whole.2 l fc'' (by simp [FHeap.union_apply, e, h'])
      | none =>
        simp only [e', Option.none_or] at hl
        exact hm.whole.2 l fc (by simp [FHeap.union_apply, e, (hnone l).mp e', hl])
  · intro h; apply hl
    rw [FHeap.union_apply, Option.or_eq_none_iff] at h ⊢
    exact ⟨h.1, (hnone l).mpr h.2⟩

/-- A byte of the rest is a live byte of the memory, up to `Cell.norm`. -/
theorem rest_cell (ho : FOwned own rO m) {l : Loc} {fc : FCell} (hl : rO.heap l = some fc) :
    (m.heap l).map Cell.norm = some fc.cell.norm := by
  obtain ⟨rT, -, hh⟩ := ho.holds
  have hT : rT.heap l = none := parts_off hh (by rw [hl]; simp)
  have := hh.heap.whole.1 l
  simp only [FHeap.union_apply, hT, hl, Option.none_or, Option.some_or, Option.map_some] at this
  exact this

/-- **A resource of the rest read as the memory's cells**: `rW` has exactly the bytes `W`, with no
knowledge and no ghost state, apart from the rest of the rest (a sync object's words at the
start, after their owner gives them to the rest). -/
theorem restCells {W : Loc → Prop} [DecidablePred W] {rW Y : Res}
    (ho : FOwned own (rsum rW Y) m) (hW : ∀ l, rW.heap l ≠ none ↔ W l)
    (hWk : rW.know = Know.none) (hWg : rW.gh = Ghost.unit)
    (hd : FHeap.Disjoint rW.heap Y.heap) : FOwned own (rsum (cellsAt W m) Y) m := by
  have hoff : ∀ l, ¬ W l → rW.heap l = none := fun l hl => by
    cases e : rW.heap l with
    | none => rfl
    | some _ => exact absurd ((hW l).mp (by rw [e]; simp)) hl
  refine ho.congrRestU (fun l => ?_) (fun l fc' hl => ?_) ?_ ?_
  · by_cases hl : W l
    · have hWl := (hW l).mpr hl
      have hYl := (hd l).resolve_left hWl
      obtain ⟨fc, hfc⟩ := Option.ne_none_iff_exists'.mp hWl
      have := ho.rest_cell (l := l) (fc := fc) (by simp [rsum, FHeap.union_apply, hfc])
      simp only [rsum, FHeap.union_apply, cellsAt_of hl, hYl, hfc, Option.or_none]
      cases e : m.heap l with
      | none => rw [e] at this; cases this
      | some c => rw [e] at this; simpa [Cell.norm] using this
    · simp [rsum, FHeap.union_apply, cellsAt_none hl, hoff l hl]
  · by_cases hl' : W l
    · have hYl := (hd l).resolve_left ((hW l).mpr hl')
      simp only [rsum, FHeap.union_apply, cellsAt_of hl', hYl, Option.or_none,
        Option.map_eq_some_iff] at hl
      obtain ⟨c, -, rfl⟩ := hl
      exact .inl rfl
    · simp only [rsum, FHeap.union_apply, cellsAt_none hl', Option.none_or] at hl
      exact .inr ⟨fc', by simp [rsum, FHeap.union_apply, hoff l hl', hl], rfl⟩
  · simp [rsum, cellsAt, hWk, Know.none_union]
  · simp [rsum, cellsAt, hWg]

end FOwned

end

/-! ## In a thread: the step's frame -/

namespace Conc
namespace Proto

open Zig

variable {Tgt γ α : Type} {P : Proto Tgt γ} {t : ThreadId} {G : ThreadId → γ} {m : Mem}
  {n : Nat} {own : ThreadId → Res} {rO : Res}

/-- `WP.liftMem_fownedS` whose step keeps the bytes of its whole frame, the other threads' parts
`rR` and the rest (`FStepIn` of `rR ⋆ rO`; `FStepIn.frameRight` for the rest alone), and reads only
the frame's partial shares that the thread's part shares too (`FTTriple`'s step relation: a load
needs a positive fraction, `Mem.BytesRead`; maintainer decision 2026-11-09, option (A),
`docs/sep-full-state.md` §Read shares). -/
theorem WP.liftMem_fownedR {x : MemM α} {Pa : FAssn} {Qa : α → FAssn}
    {Q : α → (ThreadId → γ) → Mem → Nat → Prop} (ht : FTTriple Pa x Qa) (ho : FOwned own rO m)
    (hc : m.current = t) (htl : t < m.threads.size) (hp : Pa (own t))
    (h : ∀ a m' r', (x.run m).run = some (.ok (a, m')) → FOwned (upd own t r') rO m' →
      Qa a r' → (∃ rR, sepN m.threads.size (partsBut own t) rR ∧
        FStepIn (rsum rR rO).owned m m' ((rsum rR rO).shared.inter (own t).shared)) →
      Q a G m' n)
    (hret : P.Partial ∨ FTTReturns Pa x := by
      first
        | exact .inl (.inl rfl)
        | exact .inl (.inr rfl)
        | assumption
        | exact .inl (by assumption)
        | exact .inl (.inr (by assumption))
        | exact .inl (.inl (by assumption))) :
    P.WP t (ConcM.liftMem x : ConcM Tgt α) Q G m n := by
  obtain ⟨rR, hR, hRO, hh⟩ := ho.part htl
  have hcs : m.FConc := ⟨by rw [hc, ho.csize]; exact htl, ho.conc.1, ho.conc.2.1⟩
  have hx := ht m (own t) _ (hh.addCurF (ho.part_noCur hR)) hp hcs (hc ▸ ho.owns t htl)
  refine WP.liftMem' (fun e he => ?_) (fun a m' hr => ?_) fun hn => hret.resolve_right fun hr => ?_
  · rw [he] at hx; exact .inr hx
  · rw [hr] at hx
    obtain ⟨r', hh', hq, hc', ho', hs⟩ := hx
    obtain ⟨hnc, hh'⟩ := hh'.dropCurF
    rw [Res.owned_addGh, Res.shared_addGh] at hs
    exact ⟨by rw [hs.threads], h a m' r' hr (ho.step hc htl hR hRO hh' hc' ho' hs.interL hnc) hq
      ⟨rR, hR, hs⟩⟩
  · obtain ⟨v, m', e⟩ := hr m (own t) _ hh hp hcs (hc ▸ ho.owns t htl)
    rw [e] at hn; simp [pure, ExceptT.pure, ExceptT.mk, ExceptT.run] at hn

end Proto
end Conc

end Zig
