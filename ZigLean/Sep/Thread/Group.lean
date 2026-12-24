import ZigLean.Sep.Thread.ThreadFacts
import ZigLean.Conc.Group

/-!
# The threads' parts over the operations of an `Io.Group`

The bytes of a group with tasks belong to no thread: its user and its tasks access them
(`GroupCell`, `ZigLean/Conc/Group.lean`). So the user lends them to the protocol's rest before the
first task (`FOwned.lendGroup`) and takes them back after the last join (`FOwned.returnGroup`). The
operations in between only record accesses to them, which keep every part (`FOwned.records`).
-/

namespace Zig

open FAssn Conc Proto

/-- The resource `r` is the group's bytes: 16 bytes at `g` that can be written, at a multiple of 8,
and nothing else that a thread can access. -/
structure GroupRes (g : Ptr) (r : Res) : Prop where
  ptr : ∃ b, g.block = some b ∧ 0 ≤ g.off
  bytes : ∀ l, GroupAt g l → ∃ fc, r.heap l = some fc ∧ (fc.cell.addr + g.off.toNat) % 8 = 0 ∧
    fc.cell.kind ≠ .constGlobal
  owned : ∀ l, r.owned l ≠ none → GroupAt g l

theorem GroupRes.cell {g : Ptr} {r : Res} (h : GroupRes g r) (l : Loc) (hl : GroupAt g l) :
    r.heap l ≠ none := by
  obtain ⟨fc, hfc, -⟩ := h.bytes l hl
  rw [hfc]; exact nofun

/-- The group's bytes as a points-to assertion. -/
theorem GroupRes.of_bytes {g : Ptr} {A S : Nat} {K : BlockKind} {bs : Array Byte} {r : Res}
    (h : up (bytesAt g A S K bs) r) (hn : bs.size = 16) (hA : (A + g.off.toNat) % 8 = 0)
    (hK : K ≠ .constGlobal) : GroupRes g r := by
  obtain ⟨⟨b, hgb, h0, -⟩, -, hgh⟩ := id h
  refine ⟨⟨b, hgb, h0⟩, fun l ⟨hb, h1, h2⟩ => ?_, fun l hl => ?_⟩
  · obtain ⟨b', o⟩ := l
    obtain ⟨fc, hfc, hc⟩ := up_bytesAt_cell h hb (j := o - g.off.toNat) (by simp only at h2; omega)
    rw [show g.off.toNat + (o - g.off.toNat) = o by simp only at h1; omega] at hfc
    exact ⟨fc, hfc, by rw [hc]; exact hA, by rw [hc]; exact hK⟩
  · rcases Res.owned_ne.mp hl with hl | hl
    · obtain ⟨hb, h1, h2⟩ := (up_bytesAt_some h hgb l).mp hl
      exact ⟨hb ▸ hgb, h1, hn ▸ h2⟩
    · rw [hgh] at hl; exact absurd hl (SCell.not_pos_iff.mpr SCell.empty_zero)

/-- A group that fills its block, with the block's extent. -/
theorem GroupRes.of_block {g : Ptr} {A S S' : Nat} {K K' : BlockKind} {bs : Array Byte} {b : BlockId}
    {r : Res} (h : (up (bytesAt g A S K bs) ⋆ bext b S' K') r) (hn : bs.size = 16)
    (hA : (A + g.off.toNat) % 8 = 0) (hK : K ≠ .constGlobal) : GroupRes g r := by
  obtain ⟨r₁, r₂, -, rfl, h₁, h₂⟩ := h
  obtain ⟨hp, hb, ho⟩ := GroupRes.of_bytes h₁ hn hA hK
  obtain rfl := bauth_eq h₂
  refine ⟨hp, fun l hl => ?_, fun l hl => ho l ?_⟩
  · obtain ⟨fc, hfc, h⟩ := hb l hl
    exact ⟨fc, by simp [FHeap.union_apply, hfc], h⟩
  · rcases (Res.owned_sep rfl rfl).mp hl with hl | hl
    · exact hl
    · rcases Res.owned_ne.mp hl with hl | hl
      · exact absurd rfl hl
      · exact absurd hl (SCell.not_pos_iff.mpr SCell.empty_zero)

namespace FOwned

variable {own : ThreadId → Res} {rO Y a rG : Res} {m m' : Mem} {t : ThreadId} {g : Ptr}

/-- Recorded accesses to bytes of the protocol's rest keep the parts and the rest. -/
theorem records {W : Loc → Prop} (ho : FOwned own rO m) (hs : m.Records W m')
    (hW : ∀ l, W l → rO.heap l ≠ none) : FOwned own rO m' := by
  obtain ⟨he, hsz, hcl, hold, hnew⟩ := hs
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

/-- The group's bytes in the protocol's rest can be accessed. -/
theorem groupBlk (ho : FOwned own rO m) (hG : GroupRes g rG)
    (hsub : ∀ l, rG.heap l ≠ none → rO.heap l = rG.heap l) : GroupBlk g m := by
  obtain ⟨⟨b, hgb, h0⟩, hbytes, -⟩ := hG
  have cell : ∀ j, j < 16 → ∃ blk, m.blocks[b]? = some blk ∧ blk.live = true ∧
      g.off.toNat + j < blk.bytes.size ∧ (blk.addr + g.off.toNat) % 8 = 0 ∧
      blk.kind ≠ .constGlobal ∧ blk.kind.mappedLo ≤ g.off.toNat + j := fun j hj => by
    obtain ⟨fc, hfc, hA, hK⟩ := hbytes (b, g.off.toNat + j) ⟨hgb, by simp only; omega, by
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
      exact ⟨blk, hb, hl, hx, ha ▸ hA, fun e => hK (by
        rw [e] at hk; cases e' : fc.cell.kind <;> rw [e'] at hk <;> first | rfl | cases hk), hlo⟩
  obtain ⟨blk, hb, hl, -, ha, hk, hlo⟩ := cell 0 (by omega)
  obtain ⟨blk', hb', -, hx, -⟩ := cell 15 (by omega)
  rw [hb] at hb'; cases hb'
  exact ⟨b, blk, hgb, hb, hl, h0, by omega, ha, by omega, hk⟩

/-- **The user lends the group's bytes** (its resource `rG`) to the protocol's rest. -/
theorem lendGroup (ho : FOwned own Y m) (ht : t < m.threads.size) (hsplit : own t = rsum a rG)
    (hd : FHeap.Disjoint a.heap rG.heap) (hG : GroupRes g rG) :
    FOwned (upd own t a) (rsum rG Y) m ∧ GroupCell g t [] m :=
  ⟨ho.give ht hsplit hd, .of_owns (ho.owns t ht).1 (by rw [ho.csize]; exact ht) fun l hl => by
    rw [hsplit]; exact Res.excl_sep rfl rfl (.inr (Res.excl_of_heap (hG.cell l hl)))⟩

/-- **The user takes the group's bytes back** when the group has no task. -/
theorem returnGroup (ho : FOwned own (rsum rG Y) m) (ht : t < m.threads.size)
    (hc : GroupCell g t [] m) (hG : GroupRes g rG) (hdY : FHeap.Disjoint rG.heap Y.heap) :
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

/-- **The end of an await or a cancel** of the tasks `tids`, all that the group had: its user takes
the group's bytes back from the protocol's rest. -/
theorem WP.groupDone_fowned {PA GA : FAssn} {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop}
    (ho : FOwned (upd own t r) (rsum rG Y) m) (hc : m.current = t) (ht : t < m.threads.size)
    (hcell : GroupCell g t tids.toList m) (hG : GroupRes g rG)
    (hdY : FHeap.Disjoint rG.heap Y.heap) (hP : PA r) (hGA : GA rG)
    (h : ∀ m' : Mem, FOwned (upd own t (rsum r rG)) Y m' → (PA ⋆ GA) (rsum r rG) →
      m'.current = t → m'.threads = m.threads →
      m'.groups = m.groups.filter (· != (g, .awaiter t)) → Q () G m' n) :
    P.WP t (ConcM.liftMem (Thread.groupDone g tids) : ConcM Tgt Unit) Q G m n := by
  subst hc
  have hb := ho.groupBlk hG fun l hl => by
    simp only [FHeap.union_apply]; cases e : rG.heap l with
    | none => exact absurd e hl
    | some _ => rfl
  obtain ⟨m', hrun, hr, hc', -⟩ := Thread.groupDone_run hb hcell
  have hd : FHeap.Disjoint r.heap rG.heap := fun l => by
    by_cases hl : rG.heap l = none
    · exact .inr hl
    · have := ho.part_off ht (l := l) (by simp [FHeap.union_apply, hl])
      rw [upd_self] at this; exact .inl this
  have ho' := (ho.records hr fun l hl => by
    simp [FHeap.union_apply, hG.cell l hl]).returnGroup (by rw [hr.threads]; exact ht) hc' hG hdY
  rw [upd_self, upd_upd] at ho'
  refine WP.liftMem (fun e he => by rw [hrun] at he; cases he) (fun a m'' hr' => ?_)
    fun hn => by rw [hrun] at hn; cases hn
  rw [hrun] at hr'; cases hr'
  exact ⟨by show m'.threads.size = _; rw [hr.threads],
    h _ (ho'.keep rfl rfl rfl rfl rfl) ⟨_, _, hd, rfl, hP, hGA⟩ hr.current hr.threads
      (by show m'.groups.filter _ = _; rw [hr.groups, hr.current])⟩

/-- `WP.groupDone_fowned` for a group that fills its block and is all that the protocol's rest
has. -/
theorem WP.groupDone_block {A S : Nat} {K : BlockKind} {bs : Array Byte} {b : BlockId} {PA : FAssn}
    {Q : Unit → (ThreadId → γ) → Mem → Nat → Prop} (ho : FOwned (upd own t r) rG m)
    (hc : m.current = t) (ht : t < m.threads.size) (hcell : GroupCell g t tids.toList m)
    (hGA : (up (bytesAt g A S K bs) ⋆ bext b S K) rG) (hP : PA r) (hn : bs.size = 16)
    (hA : (A + g.off.toNat) % 8 = 0) (hK : K ≠ .constGlobal)
    (h : ∀ m' : Mem, FOwned (upd own t (rsum r rG)) rnil m' →
      (PA ⋆ (up (bytesAt g A S K bs) ⋆ bext b S K)) (rsum r rG) →
      m'.current = t → m'.threads = m.threads →
      m'.groups = m.groups.filter (· != (g, .awaiter t)) → Q () G m' n) :
    P.WP t (ConcM.liftMem (Thread.groupDone g tids) : ConcM Tgt Unit) Q G m n :=
  WP.groupDone_fowned (by rwa [rsum_rnil]) hc ht hcell (.of_block hGA hn hA hK)
    (FHeap.disjoint_empty _) hP hGA h

end Proto
end Conc

end Zig
