import ZigLean.Sep.Thread.ThreadFacts
import ZigLean.Sep.Atomic.Atomic
import ZigLean.Conc.Group

/-!
# The threads' parts over the operations of an `Io.Group`

The bytes of a group with tasks belong to no thread: its user and its tasks access them
(`GroupCell`, `ZigLean/Conc/Group.lean`). So the user lends them to the protocol's rest before the
first task (`FOwned.lendGroup`) and takes them back after the last join (`FOwned.returnGroup`). The
operations in between record accesses to them, which keep every part (`FOwned.records`), and change
the group's token, which changes only the rest (`FOwned.setGroup`).
-/

namespace Zig

open FAssn Conc Proto

/-! ## Writes to a part of a resource -/

/-- A write keeps the locations. -/
theorem Res.writeAt_none {r : Res} {b : BlockId} {o : Nat} {bs : Array Byte} {l : Loc} :
    (r.writeAt b o bs).heap l = none ↔ r.heap l = none := by
  simp only [Res.writeAt]; split <;> simp

/-- A write to bytes that only the first summand has. -/
theorem rsum_writeAt_left {r₁ r₂ : Res} {b : BlockId} {o : Nat} {bs : Array Byte}
    (h : ∀ i, i < bs.size → r₂.heap (b, o + i) = none) :
    (rsum r₁ r₂).writeAt b o bs = rsum (r₁.writeAt b o bs) r₂ := by
  simp only [rsum, Res.writeAt, Res.mk.injEq, and_true]
  funext ⟨b', x⟩
  simp only [FHeap.union_apply]
  split
  · rename_i hl
    obtain ⟨rfl, h1, h2⟩ := hl
    have := h (x - o) (by omega)
    rw [show o + (x - o) = x by omega] at this
    simp [this]
  · rfl

/-- A write to bytes that only the second summand has. -/
theorem rsum_writeAt_right {r₁ r₂ : Res} {b : BlockId} {o : Nat} {bs : Array Byte}
    (h : ∀ i, i < bs.size → r₁.heap (b, o + i) = none) :
    (rsum r₁ r₂).writeAt b o bs = rsum r₁ (r₂.writeAt b o bs) := by
  simp only [rsum, Res.writeAt, Res.mk.injEq, and_true]
  funext ⟨b', x⟩
  simp only [FHeap.union_apply]
  split
  · rename_i hl
    obtain ⟨rfl, h1, h2⟩ := hl
    have := h (x - o) (by omega)
    rw [show o + (x - o) = x by omega] at this
    simp [this]
  · rfl

/-! ## The group's bytes -/

/-- The group's bytes `r` with the token `v`. -/
def Res.setGroup (r : Res) (g : Ptr) (v : Option ThreadId) : Res :=
  match g.block with
  | none => r
  | some b => r.writeAt b g.off.toNat (groupTokenBytes v)

/-- The first word of a group is its token. -/
theorem groupBytes_token {v : Option ThreadId} {i : Nat} (h : i < 8) :
    (groupBytes v)[i]! = (groupTokenBytes v)[i]! := by
  simp [groupBytes, getElem!_def, Array.getElem?_append, groupTokenBytes_size, h]

/-- The second word of a group does not depend on its token. -/
theorem groupBytes_state {v v' : Option ThreadId} {i : Nat} (h : 8 ≤ i) :
    (groupBytes v)[i]! = (groupBytes v')[i]! := by
  simp [groupBytes, getElem!_def, Array.getElem?_append, groupTokenBytes_size, Nat.not_lt.mpr h]

theorem writeBytes_groupToken (v v' : Option ThreadId) :
    writeBytes (groupBytes v) 0 (groupTokenBytes v') = groupBytes v' := by
  have hs := groupTokenBytes_size v'
  apply Array.ext_getElem?
  intro i
  rw [writeBytes_getElem? _ _ _ (by rw [hs, groupBytes_size]; decide)]
  simp only [groupBytes, Array.getElem?_append, groupTokenBytes_size, Nat.zero_le, true_and,
    Nat.zero_add, Nat.sub_zero]
  split <;> rfl

/-- The resource `r` is the bytes of a group with the token `v`: the 16 bytes at `g`, which can be
written, at a multiple of 8, and nothing else that a thread can access. -/
structure GroupRes (g : Ptr) (v : Option ThreadId) (r : Res) : Prop where
  ptr : ∃ b, g.block = some b ∧ 0 ≤ g.off
  bytes : ∀ l, GroupAt g l → ∃ fc, r.heap l = some fc ∧ (fc.cell.addr + g.off.toNat) % 8 = 0 ∧
    fc.cell.kind ≠ .constGlobal ∧ fc.cell.byte = (groupBytes v)[l.2 - g.off.toNat]!
  owned : ∀ l, r.owned l ≠ none → GroupAt g l

namespace GroupRes

variable {g : Ptr} {v : Option ThreadId} {r : Res}

theorem cell (h : GroupRes g v r) (l : Loc) (hl : GroupAt g l) : r.heap l ≠ none := by
  obtain ⟨fc, hfc, -⟩ := h.bytes l hl
  rw [hfc]; exact nofun

/-- The group's bytes as a points-to assertion. -/
theorem of_bytes {A S : Nat} {K : BlockKind} (h : up (bytesAt g A S K (groupBytes v)) r)
    (hA : (A + g.off.toNat) % 8 = 0) (hK : K ≠ .constGlobal) : GroupRes g v r := by
  have hn := groupBytes_size v
  obtain ⟨⟨b, hgb, h0, -⟩, -, hgh⟩ := id h
  refine ⟨⟨b, hgb, h0⟩, fun l ⟨hb, h1, h2⟩ => ?_, fun l hl => ?_⟩
  · obtain ⟨b', o⟩ := l
    obtain ⟨fc, hfc, hc⟩ := up_bytesAt_cell h hb (j := o - g.off.toNat) (by simp only at h2; omega)
    rw [show g.off.toNat + (o - g.off.toNat) = o by simp only at h1; omega] at hfc
    exact ⟨fc, hfc, by rw [hc]; exact hA, by rw [hc]; exact hK, by rw [hc]⟩
  · rcases Res.owned_ne.mp hl with hl | hl
    · obtain ⟨hb, h1, h2⟩ := (up_bytesAt_some h hgb l).mp hl
      exact ⟨hb ▸ hgb, h1, hn ▸ h2⟩
    · rw [hgh] at hl; exact absurd hl (SCell.not_pos_iff.mpr SCell.empty_zero)

/-- A group that fills its block, with the block's extent. -/
theorem of_block {A S S' : Nat} {K K' : BlockKind} {b : BlockId}
    (h : (up (bytesAt g A S K (groupBytes v)) ⋆ bext b S' K') r)
    (hA : (A + g.off.toNat) % 8 = 0) (hK : K ≠ .constGlobal) : GroupRes g v r := by
  obtain ⟨r₁, r₂, -, rfl, h₁, h₂⟩ := h
  obtain ⟨hp, hb, ho⟩ := GroupRes.of_bytes h₁ hA hK
  obtain rfl := bauth_eq h₂
  refine ⟨hp, fun l hl => ?_, fun l hl => ho l ?_⟩
  · obtain ⟨fc, hfc, h⟩ := hb l hl
    exact ⟨fc, by simp [FHeap.union_apply, hfc], h⟩
  · rcases (Res.owned_sep rfl rfl).mp hl with hl | hl
    · exact hl
    · rcases Res.owned_ne.mp hl with hl | hl
      · exact absurd rfl hl
      · exact absurd hl (SCell.not_pos_iff.mpr SCell.empty_zero)

/-- The group with another token. -/
theorem setGroup (h : GroupRes g v r) (v' : Option ThreadId) : GroupRes g v' (r.setGroup g v') := by
  obtain ⟨⟨b, hb, h0⟩, hbytes, howned⟩ := h
  have hs := groupTokenBytes_size v'
  simp only [Res.setGroup, hb]
  refine ⟨⟨b, hb, h0⟩, fun l hl => ?_, fun l hl => howned l ?_⟩
  · obtain ⟨fc, hfc, hA, hK, hB⟩ := hbytes l hl
    obtain ⟨hlb, h1, h2⟩ := hl
    have hlb : l.1 = b := (Option.some.inj (hb.symm.trans hlb)).symm
    simp only [Res.writeAt, hs]
    by_cases hx : l.2 < g.off.toNat + 8
    · rw [ite_eq_left ⟨hlb, h1, hx⟩, hfc]
      exact ⟨_, rfl, hA, hK, (groupBytes_token (by omega)).symm⟩
    · rw [ite_eq_right fun h => hx h.2.2, hfc]
      exact ⟨_, rfl, hA, hK, hB.trans (groupBytes_state (by omega))⟩
  · rcases Res.owned_ne.mp hl with hl | hl
    · exact Res.owned_of_heap fun e => hl (Res.writeAt_none.mpr e)
    · exact Res.owned_ne.mpr (.inr hl)

/-- A new token beside a resource without the group's bytes. -/
theorem setGroup_rsum {Y : Res} (h : GroupRes g v r) (hd : FHeap.Disjoint r.heap Y.heap)
    (v' : Option ThreadId) : (rsum r Y).setGroup g v' = rsum (r.setGroup g v') Y := by
  obtain ⟨b, hb, -⟩ := h.ptr
  have hs := groupTokenBytes_size v'
  simp only [Res.setGroup, hb]
  exact rsum_writeAt_left fun i hi => (hd _).resolve_left
    (h.cell _ ⟨hb, by simp only; omega, by simp only; omega⟩)

end GroupRes

/-- The group's bytes as a points-to assertion, with another token. -/
theorem sep_groupBytes_set {g : Ptr} {A S : Nat} {K : BlockKind} {v : Option ThreadId} {R : FAssn}
    {r : Res} (h : (up (bytesAt g A S K (groupBytes v)) ⋆ R) r) (v' : Option ThreadId) :
    (up (bytesAt g A S K (groupBytes v')) ⋆ R) (r.setGroup g v') := by
  obtain ⟨r₁, r₂, hd, rfl, h₁, h₂⟩ := h
  obtain ⟨⟨b, hb, -⟩, -⟩ := id h₁
  have hs := groupTokenBytes_size v'
  have hc : ∀ i, i < (groupTokenBytes v').size → r₂.heap (b, g.off.toNat + i) = none := fun i hi =>
    (hd _).resolve_left ((up_bytesAt_some h₁ hb _).mpr
      ⟨rfl, by simp only; omega, by simp only [groupBytes_size]; omega⟩)
  have := up_bytesAt_writeAt (bs' := groupTokenBytes v') (k := 0) h₁ hb
    (by rw [hs, groupBytes_size]; decide)
  rw [Nat.add_zero, writeBytes_groupToken] at this
  simp only [Res.setGroup, hb]
  exact ⟨_, r₂, fun l => (hd l).imp_left Res.writeAt_none.mpr, rsum_writeAt_left hc, this, h₂⟩

namespace FOwned

variable {own : ThreadId → Res} {rO Y a rG : Res} {m m' : Mem} {t : ThreadId} {g : Ptr}
  {v : Option ThreadId}

/-- Recorded accesses to bytes of the protocol's rest keep the parts and the rest. -/
theorem records {W : Loc → Prop} (ho : FOwned own rO m) (hs : m.Records W m')
    (hW : ∀ l, W l → rO.heap l ≠ none) : FOwned own rO m' := by
  obtain ⟨he, hsz, hcl, -, hold, hnew⟩ := hs
  generalize m'.clocks = c at he hsz hcl
  generalize m'.footprint = f at he hold hnew
  generalize m'.scOff = so at he
  subst he
  have hoff : ∀ u < m.threads.size, ∀ e ∈ f, e ∉ m.footprint →
      ¬ (e.Touches (own u).owned ∨ m.blocks.size ≤ e.block) := fun u hu e he hn => by
    obtain ⟨hw, hb⟩ := (hnew e he).resolve_left hn
    rintro (⟨x, h1, h2, h3⟩ | h)
    · exact h3 (ho.part_off_owned hu (hW _ (hw x h1 h2)))
    · exact absurd hb (Nat.not_lt.mpr h)
  refine ⟨?_, fun u hu => ⟨fun e he htc => ?_, fun e he hw htc => ?_⟩, ho.outside,
    hsz.trans ho.csize, ⟨ho.conc.1, ?_, ho.conc.2.2.keep (fun _ hl _ => hl) (fun _ _ _ h => h) hold⟩,
    ho.noCur⟩
  · obtain ⟨rT, h1, h2⟩ := ho.holds
    exact ⟨rT, h1, Holds.congrMem (m := m) rfl rfl h2⟩
  · by_cases h : e ∈ m.footprint
    · exact VClock.le_trans ((ho.owns u hu).1 e h htc) (hcl u)
    · exact absurd (htc.imp_left fun ⟨x, h1, h2, h3⟩ => ⟨x, h1, h2, Res.owned_of_excl h3⟩)
        (hoff u hu e he h)
  · by_cases h : e ∈ m.footprint
    · exact VClock.le_trans ((ho.owns u hu).2 e h hw htc) (hcl u)
    · exact absurd (htc.imp_left fun ⟨x, h1, h2, h3⟩ => ⟨x, h1, h2, Res.owned_of_shared h3⟩)
        (hoff u hu e he h)
  · obtain ⟨hd, hbd⟩ := ho.conc.2.1
    exact ⟨fun b b' blk blk' hne h1 h2 => hd b b' blk blk' hne h1 h2, fun b blk h1 => hbd b blk h1⟩

/-- **A write to bytes of the protocol's rest** keeps the parts; the rest has the new bytes. -/
theorem writeRest {b : BlockId} {blk : Block} {o : Nat} {bs : Array Byte} (ho : FOwned own rO m)
    (hb : m.blocks[b]? = some blk) (hl : blk.live = true) (hn : o + bs.size ≤ blk.bytes.size)
    (hlo : blk.kind.mappedLo ≤ o) (hK : blk.kind ≠ .constGlobal)
    (hin : ∀ i, i < bs.size → rO.heap (b, o + i) ≠ none) :
    FOwned own (rO.writeAt b o bs) (m.write b blk o bs) := by
  have hsz : (m.write b blk o bs).blocks.size = m.blocks.size := by simp [Mem.write]
  obtain ⟨rT, h1, h2⟩ := ho.holds
  refine ⟨⟨rT, h1, (h2.swap.write hb hl hn hlo hK hin).swap⟩, fun u hu => ?_, ho.outside, ho.csize,
    ⟨ho.conc.1, ld_write hb hn rfl ho.conc.2.1,
      (FStepIn.write (hF := Heap.empty) (hR := Heap.empty) hb o bs).msgCov ho.conc.2.2⟩, ho.noCur⟩
  have h := ho.owns u hu
  exact ⟨fun e he htc => h.1 e he (hsz ▸ htc), fun e he hw htc => h.2 e he hw (hsz ▸ htc)⟩

/-- The group's bytes in the protocol's rest can be accessed, and hold its token. -/
theorem groupBlk (ho : FOwned own rO m) (hG : GroupRes g v rG)
    (hsub : ∀ l, rG.heap l ≠ none → rO.heap l = rG.heap l) : GroupBlk g v m := by
  obtain ⟨⟨b, hgb, h0⟩, hbytes, -⟩ := hG
  have cell : ∀ j, j < 16 → ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧
      blk.bytes[g.off.toNat + j]? = some (groupBytes v)[j]! ∧ (blk.addr + g.off.toNat) % 8 = 0 ∧
      blk.kind ≠ .constGlobal ∧ blk.kind.mappedLo ≤ g.off.toNat + j := fun j hj => by
    obtain ⟨fc, hfc, hA, hK, hB⟩ := hbytes (b, g.off.toNat + j) ⟨hgb, by simp only; omega, by
      simp only; omega⟩
    have h := ho.rest_cell ((hsub _ (by rw [hfc]; simp)).trans hfc)
    cases e : m.heap (b, g.off.toNat + j) with
    | none => rw [e] at h; cases h
    | some c =>
      rw [e] at h
      obtain ⟨blk, hb, hl, hx, rfl⟩ := Mem.heap_some e
      obtain ⟨blk', hb', hlo⟩ := Mem.heap_some_lo e
      rw [hb] at hb'; cases hb'
      have h := Option.some.inj h
      have ha : blk.addr = fc.cell.addr := congrArg Cell.addr h
      have hk : blk.kind.norm = fc.cell.kind.norm := congrArg Cell.kind h
      have hy : blk.bytes[g.off.toNat + j] = fc.cell.byte := congrArg Cell.byte h
      simp only [Nat.add_sub_cancel_left] at hB
      exact ⟨blk, hb, hl, by rw [Array.getElem?_eq_getElem hx, hy, hB], ha ▸ hA, fun e => hK (by
        rw [e] at hk; cases e' : fc.cell.kind <;> rw [e'] at hk <;> first | rfl | cases hk), hlo⟩
  obtain ⟨blk, hb, hl, -, ha, hk, hlo⟩ := cell 0 (by omega)
  obtain ⟨blk', hb', -, hx, -⟩ := cell 15 (by omega)
  rw [hb] at hb'; cases hb'
  have hx := (Array.getElem?_eq_some_iff.mp hx).1
  have hn := groupBytes_size v
  refine ⟨b, blk, hgb, hb, hl, h0, by omega, ha, by omega, hk,
    Array.ext (by simp only [Array.size_extract]; omega) fun j h1 h2 => ?_⟩
  obtain ⟨blk', hb', -, hx', -⟩ := cell j (by omega)
  rw [hb] at hb'; cases hb'
  rw [Array.getElem_extract, (Array.getElem?_eq_some_iff.mp hx').2, getElem!_pos _ j h2]

/-- **A new token of the group** changes only the group's bytes in the protocol's rest. -/
theorem setGroup (v' : Option ThreadId) (ho : FOwned own rO m) (hG : GroupRes g v rG)
    (hsub : ∀ l, rG.heap l ≠ none → rO.heap l = rG.heap l) :
    FOwned own (rO.setGroup g v') (m.setGroup g v') := by
  obtain ⟨b, blk, hb, hblk, hl, h0, hsz, -, hlo, hk, -⟩ := ho.groupBlk hG hsub
  have hs := groupTokenBytes_size v'
  rw [Mem.setGroup_of hb hblk]
  simp only [Res.setGroup, hb]
  refine ho.writeRest hblk hl (by omega) hlo hk fun i hi => ?_
  have hc := hG.cell (b, g.off.toNat + i) ⟨hb, by simp only; omega, by simp only; omega⟩
  rw [hsub _ hc]; exact hc

/-- **The user lends the group's bytes** (its resource `rG`) to the protocol's rest. -/
theorem lendGroup (ho : FOwned own Y m) (ht : t < m.threads.size) (hsplit : own t = rsum a rG)
    (hd : FHeap.Disjoint a.heap rG.heap) (hG : GroupRes g v rG) :
    FOwned (upd own t a) (rsum rG Y) m ∧ GroupCell g t [] m :=
  ⟨ho.give ht hsplit hd, .of_owns (ho.owns t ht).1 (by rw [ho.csize]; exact ht) fun l hl => by
    rw [hsplit]; exact Res.excl_sep rfl rfl (.inr (Res.excl_of_heap (hG.cell l hl)))⟩

/-- **The user takes the group's bytes back** when the group has no task. -/
theorem returnGroup (ho : FOwned own (rsum rG Y) m) (ht : t < m.threads.size)
    (hc : GroupCell g t [] m) (hG : GroupRes g v rG) (hdY : FHeap.Disjoint rG.heap Y.heap) :
    FOwned (upd own t (rsum (own t) rG)) Y m :=
  ho.take ht hdY ((ho.owns t ht).addOwns fun e he htc => by
    rcases htc with htc | hb
    · exact hc.owns hG.owned e he htc
    · exact (ho.owns t ht).1 e he (.inr hb))

end FOwned

namespace Conc
namespace Proto

variable {Tgt γ : Type} {P : Proto Tgt γ} {t : ThreadId} {G : ThreadId → γ} {n : Nat}
  {own : ThreadId → Res} {Y r rG : Res} {m : Mem} {g : Ptr} {tids : Array ThreadId}
  {v : Option ThreadId}

/-- **The end of an await or a cancel** of the tasks `tids`, all that the group had and that its
user joined: the user takes the group's bytes back from the protocol's rest, with the token of a
group without tasks. -/
theorem WP.groupDone_fowned {PA GA : FAssn} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (ho : FOwned (upd own t r) (rsum rG Y) m) (hc : m.current = t) (ht : t < m.threads.size)
    (hcell : GroupCell g t [] m) (hG : GroupRes g v rG) (hv : tids.isEmpty = true → v = none)
    (hdY : FHeap.Disjoint rG.heap Y.heap) (hP : PA r) (hGA : GA (rG.setGroup g none))
    (h : ∀ m' : Mem, FOwned (upd own t (rsum r (rG.setGroup g none))) Y m' →
      (PA ⋆ GA) (rsum r (rG.setGroup g none)) → m'.current = t → m'.threads = m.threads →
      m'.groups = m.groups.filter (· != (g, .awaiter t)) → Q () G m' n) :
    P.WP t (ConcM.liftMem (Thread.groupDone g tids) : ConcM Tgt Unit) Q G m n := by
  subst hc
  have hsub : ∀ l, rG.heap l ≠ none → (rsum rG Y).heap l = rG.heap l := fun l hl => by
    simp only [FHeap.union_apply]; cases e : rG.heap l with
    | none => exact absurd e hl
    | some _ => rfl
  obtain ⟨m', hrun, hr, hc', -⟩ := Thread.groupDone_run (ho.groupBlk hG hsub) hcell hv
  have hdom : ∀ l, (rG.setGroup g none).heap l = none ↔ rG.heap l = none := fun l => by
    unfold Res.setGroup; split
    · exact .rfl
    · exact Res.writeAt_none
  have hd : FHeap.Disjoint r.heap (rG.setGroup g none).heap := fun l => by
    by_cases hl : rG.heap l = none
    · exact .inr ((hdom l).mpr hl)
    · have := ho.part_off ht (l := l) (by simp [FHeap.union_apply, hl])
      rw [upd_self] at this; exact .inl this
  have ho' := (((ho.records hr fun l hl => by simp [FHeap.union_apply, hG.cell l hl]).keep
    (m' := { m' with groups := m'.groups.filter (· != (g, .awaiter m'.current)) })
    rfl rfl rfl rfl rfl).setGroup none hG hsub)
  rw [hG.setGroup_rsum hdY] at ho'
  generalize hm : Mem.setGroup _ g none = mf at ho' hrun
  rw [Mem.setGroup_eq] at hm
  have hcl : mf.clocks = m'.clocks := by rw [← hm]
  have hfp : mf.footprint = m'.footprint := by rw [← hm]
  have hth : mf.threads = m.threads := by rw [← hm]; exact hr.threads
  have ho' := ho'.returnGroup (by rw [hth]; exact ht) (hc'.congr hcl hfp) (hG.setGroup none)
    fun l => (hdY l).imp_left (hdom l).mpr
  rw [upd_self, upd_upd] at ho'
  refine WP.liftMem (fun e he => by rw [hrun] at he; cases he) (fun a m'' hr' => ?_)
    fun hn => by rw [hrun] at hn; cases hn
  rw [hrun] at hr'; cases hr'
  exact ⟨by rw [hth], h _ ho' ⟨_, _, hd, rfl, hP, hGA⟩ (by rw [← hm]; exact hr.current) hth
    (by rw [← hm]; show m'.groups.filter _ = _; rw [hr.groups, hr.current])⟩

/-- `WP.groupDone_fowned` for a group that fills its block and is all that the protocol's rest
has. -/
theorem WP.groupDone_block {A S : Nat} {K : BlockKind} {b : BlockId} {PA : FAssn}
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop} (ho : FOwned (upd own t r) rG m)
    (hc : m.current = t) (ht : t < m.threads.size) (hcell : GroupCell g t [] m)
    (hGA : (up (bytesAt g A S K (groupBytes v)) ⋆ bext b S K) rG)
    (hv : tids.isEmpty = true → v = none) (hP : PA r)
    (hA : (A + g.off.toNat) % 8 = 0) (hK : K ≠ .constGlobal)
    (h : ∀ (m' : Mem) (r' : Res), FOwned (upd own t r') rnil m' →
      (PA ⋆ (up (bytesAt g A S K (groupBytes none)) ⋆ bext b S K)) r' →
      m'.current = t → m'.threads = m.threads →
      m'.groups = m.groups.filter (· != (g, .awaiter t)) → Q () G m' n) :
    P.WP t (ConcM.liftMem (Thread.groupDone g tids) : ConcM Tgt Unit) Q G m n :=
  WP.groupDone_fowned (by rwa [rsum_rnil]) hc ht hcell (.of_block hGA hA hK) hv
    (FHeap.disjoint_empty _) hP (sep_groupBytes_set hGA none) fun m' => h m' _

end Proto
end Conc

end Zig
