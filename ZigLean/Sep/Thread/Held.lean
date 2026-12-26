import ZigLean.Sep.Thread.ThreadRest
import ZigLean.Conc.Base.Lock

/-!
# Every access to a held byte happened before a holder

`Mem.OwnsRes` orders the accesses to a thread's *exclusive* bytes before its clock, but only the
writes to its shared ones: another holder may still read. So `FOwned.join` asks for `Mem.OwnsGather`
where two read shares add up to the whole. A protocol whose shares stay in the threads' parts has it
from one invariant, `Mem.Held own rO`: **every recorded access to a byte that some part holds, and the
protocol's rest does not, happened before a thread whose part holds it.** Read shares are accounted
for exactly (`SCell.Total`), so no step of a thread drops or finds a share (`Holds.owned_sub'`), and
the invariant is kept by every step of a thread (`Held.step`), by a step that touches no part's byte
(`Held.frame`), by a spawn that splits a part (`Held.fork`) and by a join (`Held.join`). A join then
gathers read shares with no premise (`FOwned.gather_of_held` for `FOwned.join`): the two parts are
the last holders of what they gather. The rest is excluded since no clock is known of a share that a
thread put there.
-/

namespace Zig
section

open FAssn Conc Proto

/-- **Every recorded access to a byte that a part holds, and the rest `rO` does not, happened before
a thread whose part holds it** (module doc). -/
def Mem.Held (m : Mem) (own : ThreadId → Res) (rO : Res) : Prop :=
  ∀ e ∈ m.footprint, ∀ x, e.off ≤ x → x < e.off + e.len → rO.owned (e.block, x) = none →
    ∀ v, (own v).owned (e.block, x) ≠ none →
      ∃ u, (own u).owned (e.block, x) ≠ none ∧ VClock.le e.clock (m.clocks[u]!) = true

theorem rnil_owned (l : Loc) : rnil.owned l = none := by
  simp [rnil, Res.owned, FHeap.empty, SCell.cell_zero]

/-- A resource is determined by an iterated conjunction of assertions that each determine one. -/
theorem sepN_inj {f : Nat → FAssn} (hf : ∀ j r r', f j r → f j r' → r = r') :
    ∀ {n : Nat} {r r' : Res}, sepN n f r → sepN n f r' → r = r'
  | 0, r, r', ⟨h1, h2, h3⟩, ⟨h1', h2', h3'⟩ => by
    rw [res_eta r, res_eta r', h1, h2, h3, h1', h2', h3']
  | n + 1, _, _, ⟨_, _, _, rfl, h1, h2⟩, ⟨_, _, _, rfl, h1', h2'⟩ => by
    rw [hf n _ _ h1 h1', sepN_inj hf h2 h2']

/-- A byte of an iterated conjunction is a byte of a conjunct. -/
theorem sepN_owned_ex {f : Nat → FAssn} {l : Loc} : ∀ {n : Nat} {r : Res}, sepN n f r →
    r.owned l ≠ none → ∃ j rj, f j rj ∧ rj.owned l ≠ none
  | 0, r, ⟨h1, h2, h3⟩, hl => by
    rw [res_eta r, h1, h2, h3] at hl; exact absurd (rnil_owned l) hl
  | n + 1, _, ⟨r₁, _, _, rfl, h1, h2⟩, hl =>
    ((Res.owned_sep rfl rfl).mp hl).elim (fun h => ⟨n, r₁, h1, h⟩) (sepN_owned_ex h2)

theorem partsBut_inj {own : ThreadId → Res} {n t : Nat} {r r' : Res}
    (h : sepN n (partsBut own t) r) (h' : sepN n (partsBut own t) r') : r = r' :=
  sepN_inj (fun j r r' h h' => by
    unfold partsBut at h h'
    split at h
    · rename_i e
      rw [if_pos e] at h'
      rw [res_eta r, res_eta r', h.1, h.2.1, h.2.2, h'.1, h'.2.1, h'.2.2]
    · rename_i e
      rw [if_neg e] at h'
      exact Eq.trans h (Eq.symm h')) h h'

/-- The other parts do not depend on `t`'s. -/
theorem partsBut_upd {own : ThreadId → Res} {t : ThreadId} {r : Res} :
    partsBut (upd own t r) t = partsBut own t := by
  funext j
  unfold partsBut
  split
  · rfl
  · rename_i h; unfold partOf; rw [upd_ne _ _ h]

/-- **A resource's byte that is not exclusive is a byte of the frame too**: the shares at a byte add
up to nothing or to the whole of one cell. -/
theorem Holds.frame_of_shared {m : Mem} {r rF : Res} (hh : Holds m r rF) {l : Loc}
    (h : r.shared l ≠ none) : rF.owned l ≠ none := fun hn => by
  obtain ⟨hr, hw, hp⟩ := Res.shared_ne.mp h
  have hF : ¬ (rF.gh.share l).Pos := fun h => Res.owned_ne.mpr (.inr h) hn
  rcases hh.heap.total l with e | ⟨c, e⟩
  · rw [Ghost.add_share] at e
    exact SCell.not_pos_iff.mpr SCell.empty_zero (e ▸ SCell.pos_add_iff.mpr (.inl hp))
  · rw [Ghost.add_share, (SCell.not_pos_iff.mp hF).eq, SCell.add_zero] at e
    exact hw ⟨c, by rw [e, SCell.of_self]; decide⟩

/-- A byte that a resource holds exclusively is no byte of the frame. -/
theorem Holds.frame_none_of_excl {m : Mem} {r rF : Res} (hh : Holds m r rF) {l : Loc}
    (h : r.excl l ≠ none) : rF.owned l = none :=
  Classical.byContradiction fun hF =>
    hh.swap.frame_shared hF (Res.owned_of_excl h) (Res.excl_shared_disj h)

/-- A thread whose part holds a byte exists. -/
theorem FOwned.lt_of_owned {own : ThreadId → Res} {rO : Res} {m : Mem} {v : ThreadId} {l : Loc}
    (ho : FOwned own rO m) (hv : (own v).owned l ≠ none) : v < m.threads.size :=
  Classical.byContradiction fun hn => by
    have h0 := ho.outside v (Nat.le_of_not_lt hn)
    rw [res_eta (own v), h0.1, h0.2.1, h0.2.2] at hv
    exact hv (rnil_owned l)

/-- A byte that a part holds is live. -/
theorem FOwned.live_of_owned {own : ThreadId → Res} {rO : Res} {m : Mem} {v : ThreadId} {l : Loc}
    (ho : FOwned own rO m) (hv : (own v).owned l ≠ none) : m.heap l ≠ none := by
  obtain ⟨_, -, -, hh⟩ := ho.part (ho.lt_of_owned hv)
  obtain ⟨⟨c, hc⟩, -⟩ := hh.live_of_owned hv
  rw [hc]; nofun

namespace Mem.Held

variable {own : ThreadId → Res} {rO rO' : Res} {m m' : Mem} {t u c : ThreadId}

/-- **One thread holds every byte that the rest does not**: its shares are whole, so it owns them. -/
theorem of_alone (ho : FOwned own rO m) (hs : ∀ u, u ≠ t → own u = rnil) : m.Held own rO :=
  fun e he x h1 h2 hx v hv => by
    obtain rfl : v = t := Classical.byContradiction fun h => by
      rw [hs v h] at hv; exact hv (rnil_owned _)
    have hvs := ho.lt_of_owned hv
    refine ⟨v, hv, (ho.owns v hvs).1 e he (.inl ⟨x, h1, h2,
      (Res.excl_or_shared hv).resolve_right fun h => ?_⟩)⟩
    obtain ⟨rR, hR, -, hh⟩ := ho.part hvs
    rcases (Res.owned_sep rfl rfl).mp (hh.frame_of_shared h) with h | h
    · obtain ⟨j, rj, hj, hl⟩ := sepN_owned_ex hR h
      unfold partsBut at hj
      split at hj
      · rw [res_eta rj, hj.1, hj.2.1, hj.2.2] at hl; exact hl (rnil_owned _)
      · rename_i e; rw [hj, hs j e] at hl; exact hl (rnil_owned _)
    · exact h hx

/-- The rest may hold more bytes. -/
theorem rest (hh : m.Held own rO) (h : ∀ l, rO.owned l ≠ none → rO'.owned l ≠ none) :
    m.Held own rO' := fun e he x h1 h2 hx =>
  hh e he x h1 h2 (Classical.byContradiction fun hn => h _ hn hx)

/-- Only the parts' and the rest's bytes matter. -/
theorem congr {own' : ThreadId → Res} (hh : m.Held own rO) (h : ∀ v, (own' v).owned = (own v).owned)
    (hO : rO'.owned = rO.owned) : m.Held own' rO' := fun e he x h1 h2 hx v hv => by
  simp only [h, hO] at hx hv ⊢
  exact hh e he x h1 h2 hx v hv

/-- **A step of thread `t`** with a new part `r'` keeps it (`FOwned.step`; the step is
`WP.liftMem_fownedR`'s). -/
theorem step {r' : Res} (hh : m.Held own rO) (ho : FOwned own rO m) (hc : m.current = t)
    (ht : t < m.threads.size) (ho' : FOwned (upd own t r') rO m')
    (hs : ∃ rR, sepN m.threads.size (partsBut own t) rR ∧
      FStepIn (rsum rR rO).owned m m' ((rsum rR rO).shared.inter (own t).shared)) :
    m'.Held (upd own t r') rO := by
  obtain ⟨rR, hR, hs⟩ := hs
  have ht' : t < m'.threads.size := by rw [hs.threads]; exact ht
  obtain ⟨_, hR₁, -, hp⟩ := ho.part ht
  obtain rfl := partsBut_inj hR hR₁
  obtain ⟨_, hR₂, -, hp'⟩ := ho'.part ht'
  rw [partsBut_upd, hs.threads] at hR₂
  obtain rfl := partsBut_inj hR hR₂
  rw [upd_self] at hp'
  intro e he x h1 h2 hx v hv
  have hown' := ho'.owns t ht'
  rw [upd_self] at hown'
  by_cases hex : r'.excl (e.block, x) ≠ none
  · exact ⟨t, by rw [upd_self]; exact Res.owned_of_excl hex, hown'.1 e he (.inl ⟨x, h1, h2, hex⟩)⟩
  -- the byte is in the frame, so live before and after, and `t` holds it after iff it held it before
  have hF : (rsum rR rO).owned (e.block, x) ≠ none := by
    by_cases hvt : v = t
    · subst hvt
      rw [upd_self] at hv
      exact hp'.frame_of_shared ((Res.excl_or_shared hv).resolve_left hex)
    · rw [upd_ne _ _ hvt] at hv
      exact (Res.owned_sep rfl rfl).mpr (.inl (partsBut_owned hR (ho.lt_of_owned hv) hvt _ hv))
  have hlive := (hp.swap.live_of_owned hF).1
  have hlive' := (hp'.swap.live_of_owned hF).1
  have back : ∀ w, (own w).owned (e.block, x) ≠ none →
      (upd own t r' w).owned (e.block, x) ≠ none := fun w hw => by
    by_cases hwt : w = t
    · subst hwt; rw [upd_self]; exact hp'.owned_sub' hp hlive' hw
    · rwa [upd_ne _ _ hwt]
  have hv₀ : (own v).owned (e.block, x) ≠ none := by
    by_cases hvt : v = t
    · subst hvt; rw [upd_self] at hv; exact hp.owned_sub' hp' hlive hv
    · rwa [upd_ne _ _ hvt] at hv
  have old : ∀ e₀ ∈ m.footprint, e.Narrows e₀ →
      ∃ u, (upd own t r' u).owned (e.block, x) ≠ none ∧
        VClock.le e.clock (m'.clocks[u]!) = true := fun e₀ he₀ hn => by
    have hck := hn.clock
    obtain ⟨-, hb, -, h3, h4, -⟩ := hn
    rw [hb] at hx hv₀ back ⊢
    obtain ⟨u, hu, hle⟩ := hh e₀ he₀ x (Nat.le_trans h3 h1) (Nat.lt_of_lt_of_le h2 h4) hx v hv₀
    exact ⟨u, back u hu, VClock.le_trans hck (VClock.le_trans hle (hs.clock u))⟩
  rcases hs.fpc e he with ⟨e₀, he₀, hn⟩ | hle
  · exact old e₀ he₀ hn
  · rcases hs.fp e he with ⟨e₀, he₀, hn⟩ | ⟨-, hr, -, -⟩
    · exact old e₀ he₀ hn
    · exact ⟨t, back t (Res.owned_of_shared (Heap.inter_ne.mp (hr x h1 h2 hF).2).2), hc ▸ hle⟩

/-- **A step that touches no byte of a part** (an op at a byte of the protocol's rest) keeps it. -/
theorem frame {hF : Heap} (hh : m.Held own rO) (hs : FStepIn hF m m')
    (hO : ∀ l, rO'.owned l = none → rO.owned l = none)
    (hown : ∀ v l, (own v).owned l ≠ none → rO.owned l = none → hF l ≠ none) :
    m'.Held own rO' := fun e he x h1 h2 hx v hv => by
  rcases hs.fp e he with ⟨e₀, he₀, hn⟩ | ⟨-, hr, -, -⟩
  · have hck := hn.clock
    obtain ⟨-, hb, -, h3, h4, -⟩ := hn
    rw [hb] at hx hv ⊢
    obtain ⟨u, hu, hle⟩ :=
      hh e₀ he₀ x (Nat.le_trans h3 h1) (Nat.lt_of_lt_of_le h2 h4) (hO _ hx) v hv
    exact ⟨u, hu, VClock.le_trans hck (VClock.le_trans hle (hs.clock u))⟩
  · exact absurd ⟨x, h1, h2, hown v _ hv (hO _ hx)⟩ hr.empty

/-- **A spawn**: the parent `t` gives `r₂` of its part `r₁ ⋆ r₂` to the child `c`. -/
theorem fork {r₁ r₂ : Res} {gt : Bool} (hh : m.Held own rO) (ho : FOwned own rO m)
    (ht : t < m.threads.size) (hsplit : own t = rsum r₁ r₂)
    (hf : ((Thread.forkWith gt).run { m with current := t }).run = some (.ok (c, m'))) :
    m'.Held (upd (upd own t r₁) c r₂) rO := by
  obtain ⟨hg, hnew⟩ := fork_mem_clocks ht ho.csize hf
  rw [Proto.forkWith_run] at hf
  simp only [Option.some.injEq, Except.ok.injEq, Prod.mk.injEq] at hf
  obtain ⟨rfl, hm⟩ := hf
  have hfp : m'.footprint = m.footprint := by rw [← hm]
  have hct : t ≠ m.threads.size := Nat.ne_of_lt ht
  intro e he x h1 h2 hx v hv
  rw [hfp] at he
  -- some thread held the byte before
  have hv₀ : ∃ w, (own w).owned (e.block, x) ≠ none := by
    by_cases hvc : v = m.threads.size
    · subst hvc; rw [upd_self] at hv
      exact ⟨t, by rw [hsplit]; exact (Res.owned_sep rfl rfl).mpr (.inr hv)⟩
    · rw [upd_ne _ _ hvc] at hv
      by_cases hvt : v = t
      · subst hvt; rw [upd_self] at hv
        exact ⟨v, by rw [hsplit]; exact (Res.owned_sep rfl rfl).mpr (.inl hv)⟩
      · rw [upd_ne _ _ hvt] at hv; exact ⟨v, hv⟩
  obtain ⟨w, hw⟩ := hv₀
  obtain ⟨u, hu, hle⟩ := hh e he x h1 h2 hx w hw
  by_cases hut : u = t
  · subst hut
    rw [hsplit] at hu
    rcases (Res.owned_sep rfl rfl).mp hu with h | h
    · exact ⟨u, by rw [upd_ne _ _ hct, upd_self]; exact h, VClock.le_trans hle (hg u)⟩
    · exact ⟨m.threads.size, by rw [upd_self]; exact h, VClock.le_trans hle hnew⟩
  · have huc : u ≠ m.threads.size := Nat.ne_of_lt (ho.lt_of_owned hu)
    exact ⟨u, by rw [upd_ne _ _ huc, upd_ne _ _ hut]; exact hu, VClock.le_trans hle (hg u)⟩

/-- **A join of `u` by `t`**, which takes its part. -/
theorem join (hh : m.Held own rO) (htc : t < m.clocks.size) (hut : u ≠ t)
    (hj : ((Thread.join u).run { m with current := t }).run = some (.ok ((), m'))) :
    m'.Held (upd (upd own u rnil) t (rsum (own t) (own u))) rO := by
  obtain ⟨rec, -, -, rfl⟩ := Proto.join_eq hj
  -- `t` or `u` held a byte iff `t` holds it now
  have hk : ∀ (w : ThreadId) (l : Loc), (own w).owned l ≠ none →
      (upd (upd own u rnil) t (rsum (own t) (own u)) (if w = u then t else w)).owned l ≠ none :=
    fun w l hw => by
      by_cases hwu : w = u
      · subst hwu; rw [if_pos rfl, upd_self]; exact (Res.owned_sep rfl rfl).mpr (.inr hw)
      · rw [if_neg hwu]
        by_cases hwt : w = t
        · subst hwt; rw [upd_self]; exact (Res.owned_sep rfl rfl).mpr (.inl hw)
        · rwa [upd_ne _ _ hwt, upd_ne _ _ hwu]
  intro e he x h1 h2 hx v hv
  have hv₀ : ∃ w, (own w).owned (e.block, x) ≠ none := by
    by_cases hvt : v = t
    · subst hvt; rw [upd_self] at hv
      rcases (Res.owned_sep rfl rfl).mp hv with h | h
      · exact ⟨v, h⟩
      · exact ⟨u, h⟩
    · rw [upd_ne _ _ hvt] at hv
      by_cases hvu : v = u
      · subst hvu; rw [upd_self] at hv
        exact absurd (rnil_owned _) hv
      · rw [upd_ne _ _ hvu] at hv; exact ⟨v, hv⟩
  obtain ⟨w, hw⟩ := hv₀
  obtain ⟨z, hz, hle⟩ := hh e he x h1 h2 hx w hw
  refine ⟨_, hk z _ hz, VClock.le_trans hle ?_⟩
  by_cases hzu : z = u
  · rw [if_pos hzu, Proto.getElem!_set!_ite, if_pos ⟨rfl, htc⟩, hzu]
    exact VClock.le_merge_right _ _
  · rw [if_neg hzu, Proto.getElem!_set!_ite]
    split
    · rename_i e; rw [e.1]
      exact VClock.le_trans (VClock.le_bump _ _) (VClock.le_merge_left _ _)
    · exact VClock.le_refl _

end Mem.Held

/-- **The join gathers what the two parts hold**: they are the last holders of a byte that is
exclusive in their sum. -/
theorem FOwned.gather_of_held {own : ThreadId → Res} {rO : Res} {m m' : Mem} {t u : ThreadId}
    (ho : FOwned own rO m) (hh : m.Held own rO) (ht : t < m.threads.size) (hut : u ≠ t)
    (hj : ((Thread.join u).run { m with current := t }).run = some (.ok ((), m'))) :
    m'.OwnsGather t (own t) (own u) := by
  have htc : t < m.clocks.size := by rw [ho.csize]; exact ht
  have hhj := hh.join htc hut hj
  obtain ⟨rec, hr, -, hm⟩ := Proto.join_eq hj
  have hul : u < m.threads.size := (Array.getElem?_eq_some_iff.mp hr).1
  have hown : m'.Owns t ((own t).excl) ∧ m'.Owns t (own u).excl := by
    have := Mem.Owns.join (ho.owns t ht).1 (ho.owns u hul).1 htc hj
    exact ⟨this.left, this.right⟩
  obtain ⟨rR, hR, hRO, hp⟩ := ho.part ht
  have hR' := hR
  rw [sepN_pick hul] at hR'
  obtain ⟨ru, rR', hdu, rfl, hru, hR'⟩ := hR'
  have hut' : ¬ @Eq Nat u t := hut
  simp only [partsBut, hut', ↓reduceIte] at hru
  subst hru
  intro l₀ _ e he htc'
  refine htc'.elim (fun ⟨x, h1, h2, h3⟩ => ?_) fun hb => hown.1 e he (.inr hb)
  obtain ⟨hx, ha, hb⟩ := Res.gathered_ne.mp h3
  obtain ⟨hat, hbu⟩ := Res.shared_of_gathered h3
  -- no other part, nor the rest, holds the byte
  have hd := FHeap.disjoint_union_right.mp hp.disj
  have hrest : (rsum rR' rO).owned (e.block, x) = none := by
    have h12 : Holds m (rsum (own t) (own u)) (rsum rR' rO) := by
      refine hp.regroup ?_ ?_
      · have h1 := FHeap.disjoint_union_right.mp hd.1
        have h2 := FHeap.disjoint_union_left.mp hRO
        exact FHeap.disjoint_union_left.mpr ⟨FHeap.disjoint_union_right.mpr ⟨h1.2, hd.2⟩,
          FHeap.disjoint_union_right.mpr ⟨hdu, h2.1⟩⟩
      · show rsum (rsum (own t) (own u)) (rsum rR' rO) = rsum (own t) (rsum (rsum (own u) rR') rO)
        rw [rsum_assoc, rsum_assoc (a := own u)]
    exact h12.frame_none_of_excl hx
  have hO : rO.owned (e.block, x) = none := Classical.byContradiction fun h =>
    (Res.owned_sep rfl rfl).mpr (.inr h) hrest
  have he₀ : e ∈ m.footprint := by rw [hm] at he; exact he
  obtain ⟨w, hw, hle⟩ := hhj e he x h1 h2 hO t (by
    rw [upd_self]; exact Res.owned_of_excl hx)
  by_cases hwt : w = t
  · rw [hwt] at hle; exact hle
  · exfalso
    rw [upd_ne _ _ hwt] at hw
    by_cases hwu : w = u
    · subst hwu; rw [upd_self] at hw
      exact hw (by simp [rnil, Res.owned, FHeap.empty, SCell.cell_zero])
    · rw [upd_ne _ _ hwu] at hw
      obtain ⟨rj, hf, hs⟩ := sepN_owned hR' (ho.lt_of_owned hw)
      have hwt' : ¬ @Eq Nat w t := hwt
      have hwu' : ¬ @Eq Nat w u := hwu
      simp only [partsBut, hwt', hwu', ↓reduceIte] at hf
      cases hf
      exact (Res.owned_sep rfl rfl).mpr (.inl (hs _ hw)) hrest

end
end Zig
