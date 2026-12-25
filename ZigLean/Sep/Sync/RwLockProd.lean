import ZigLean.Sep.Sync.RwLockImpl
import ZigLean.Sep.Sync.CondProd

/-!
# The reader/writer lock's two-lock product

(ledger #two-lock-product, item (5).) `FRw.Fits` (`ZigLean/Sep/Sync/RwLockImpl.lean`) states the
protocol with the reader/writer lock as two lock views of one invariant: the outer mutex `M` with
the rwlock as its primitive (`M.Fits W.prim P UM _`) and the semaphore next to its mutex `L`
(`S.Fits P US _`). `M` and `L` are one pair over the ghost value (`FRw.pair`), so both views are
the two-lock product of `ZigLean/Sep/Sync/LockProd.lean`: `M`'s rest is `L`'s side next to a
common rest (`UM = FLock.Pair.U L U₀`), and `L`'s rest is `M`'s side next to it
(`US = FLock.Pair.U M U₀`), with the client's base `U₀` at the common rest. This module builds
the views from `U₀` and the client's obligations stated at `U₀`.

- **The rwlock's invariant at the common rest.** The client's `U₀` keeps `W.Inv` at the common
  rest; `FRw.Inv.frame` gives it at `M`'s rest (`L`'s side next to the common rest), the
  primitive's `Sub` of `M`'s view.
- **The rwlock's own steps keep the product** (`FRw.U_step`, `M.Fits.kstep` at `Step`): `L` is
  kept over the atomic op at the state word (`FLock.Pair.Keeps.wordStep`): the op changes no
  place or held resource of `L`, and `L`'s resource (the count and the pool) only through
  `RwPosted`, which the op keeps (`Step`'s iff, `cnt_posted`/`cnt_idle`,
  `pool_posted`/`pool_idle`); `t`'s new part stays apart from what it holds of `L`, which lies in
  `M`'s rest (`M`'s invariant after the step). The invariants' own splits of the rest identify
  `Step`'s free resources with the common rest's (`Split.unique`): `L`'s side lies in the rest of
  the rest, which the op keeps, so the common rest after the step is the word's new cells, the
  new free resource and the same rest of the rest, and the rwlock's invariant holds there
  (`Inv.unframe`). The client keeps `U₀` given these facts (`W.Moves` at the common rest); the
  semaphore's primitive's rest there stays (`FRw.semSub_step`), when the protected resource is off
  the condition's words.
- **Either lock's own steps keep the rwlock's invariant at the common rest** (`FRw.Inv.otherStep`,
  for a client's `U₀` over `FLock.Fits.stable` in either view): the common rest owns no byte of the
  stepping lock's word, so `Inv.lockStep` applies.
- **The readers' shares** (`FRw.Shares`, for a client's `U₀`): while a reader is in, each part
  holds exactly its place's fraction of each cell of the readers' heap, which gives `Inv.stepIn`'s
  `hrd` (`Shares.rd`) and is kept by counting (`Shares.keep`, `Shares.congr`;
  `FLock.Inv.share_keep`).
- **The outer mutex's view** (`FRw.fitsM`): `FLock.Pair.fits` at `K := W.prim` with `ok` the
  client's `okM` at `L`'s `away` and the rwlock's calm places (`FRw.Fits.m`). The product gives
  the queue premise (`away`), `M`'s `gather` (`M.R = emp`), `ok_calm` (the calm places are out
  of the semaphore's code), `sub` and `kstep`; the client gives its own `U₀`'s obligations, its
  stability only over the steps of `M`'s code at a calm place.
- **The semaphore's view** (`FRw.fitsS`): `FLock.Pair.fits` of the swapped pair at
  `K := S.prim` with `ok` the client's `okS` at `M`'s `away`/`holdsAway`. Its steps keep the
  product by `FLock.Pair.U_semStep` (`ZigLean/Sep/Sync/CondProd.lean`); `M`'s side owns no byte
  of the condition's words (`M.R = emp` and the layout, `c_apart`), `L`'s resource shares no
  cell (`lR_unshared`), and a waiter of the condition is `away` from `M` or holds it at
  `holdsAway` with the epoch in `M`'s nest (the client's `hsleep`).
- **The protocol** (`FRw.Fits.ofProduct`): both views, and the client's obligations at `U₀` for
  the rest of `FRw.Fits`. A relabel of one lock around the other's code (the nap and unnap, the
  `away` relabels) keeps the other lock (`FLock.Pair.U_setA`); the writer's take and the last
  reader's give at the semaphore keep the outer mutex's place and held resource, which has no
  bytes, so it stays kept (`FLock.Pair.U_relabel`).
-/

namespace Zig

open FAssn Conc Proto

namespace FRw

variable {γ X Y : Type} {M L : FLock γ} {C : FCond γ} {S : FSem γ Y L C} {W : FRw γ X Y M L C S}

/-! ## The rwlock's own steps keep the product -/

/-- **A step of the rwlock's own code keeps the two-lock product's rest** at the outer mutex
(`M.Fits.kstep` at `Step`, module doc): `L` stays kept at the same free and holders' resources,
and the common rest after the step is `rX₀'`, the word's new cells beside the new free resource
and the same rest of the rest (`Moves` at the common rest), where the rwlock's invariant holds.
The client keeps its base `U₀` (`hcl`), which keeps the rwlock's invariant (`hsub`). -/
theorem U_step {U₀ : (ThreadId → γ) → Res → Mem → Prop} {t : ThreadId} {G G' : ThreadId → γ}
    {rX rX' : Res} {m m' : Mem} (hs : W.Step t G rX m G' rX' m')
    (hU : FLock.Pair.U L U₀ G rX m) (hsub : ∀ G rX m, U₀ G rX m → W.Inv G rX m)
    (hcl : ∀ sB rL rH rX₀ rX₀' rY rY', rX = rsum sB rX₀ → rX' = rsum sB rX₀' →
      Res.Sim sB (FLock.side L m rL rH) → L.Keeps G m rL rH rX₀ →
      L.Keeps G' m' rL rH rX₀' → U₀ G rX₀ m → W.Inv G' rX₀' m' →
      rX₀ = rsum (W.st.cellsR m) rY → rX₀' = rsum (W.st.cellsR m') rY' →
      W.Moves G m rY G' m' rY' → U₀ G' rX₀' m') :
    FLock.Pair.U L U₀ G' rX' m' := by
  obtain ⟨hM, -, hM', hWI', -, ⟨hr, hfs⟩, hoth, hx, -, -, hlph, hlheld, -, -, -, -, hpost, rF, rF',
    rO, he, he', hsp, hsp'⟩ := hs
  obtain ⟨sB, rL, rH, rX₀, rfl, hsB, hk, hu⟩ := hU
  have hf := hk.facts
  have := S.hasWord
  have hbL : L.BlkOk m := hf.w.blk
  have hI₀ := hsub _ _ _ hu
  obtain ⟨rF₀, rO₀, rfl, hsp₀, -⟩ := hI₀.split
  -- the pieces of the common rest, apart from `L`'s side as the rest stores it (`sB`)
  have hsX := hsB.disj hk.side_disj
  have hsX1 := FHeap.disjoint_union_right.mp hsX
  have hsX2 := FHeap.disjoint_union_right.mp hsX1.2
  -- `L`'s side owns no byte of the state word: the word's cells are in the common rest, and `M`'s
  -- rest holds them as cells, so no share of them
  have hcell : ∀ l, W.st.In l →
      (rsum (W.st.cellsR m) (rsum rF₀ rO₀)).heap l ≠ none := fun l hl e =>
    cellsAt_some hl (hI₀.ok.cellIn hl) (rsum_heap_none.mp e).1
  have hsW : ∀ l, W.st.In l → sB.heap l = none := fun l hl =>
    (hsX l).resolve_right (hcell l hl)
  have hsO : ∀ l, W.st.In l → (FLock.side L m rL rH).owned l = none := by
    intro l hl
    obtain ⟨rLM, hoM, -⟩ := hM.rest
    have hne : (rsum (M.wordR m) (rsum rLM (rsum sB
        (rsum (W.st.cellsR m) (rsum rF₀ rO₀))))).heap l ≠ none := fun e =>
      hcell l hl (rsum_heap_none.mp (rsum_heap_none.mp (rsum_heap_none.mp e).2).2).2
    have hns : ¬ (sB.gh.share l).Pos := fun hp' =>
      hoM.rest_noShare hne (by
        show (((M.wordR m).gh.add (rLM.gh.add (sB.gh.add
          (rsum (W.st.cellsR m) (rsum rF₀ rO₀)).gh))).share l).Pos
        simp only [Ghost.add_share]
        exact SCell.pos_add_iff.mpr (.inr (SCell.pos_add_iff.mpr (.inr
          (SCell.pos_add_iff.mpr (.inl hp'))))))
    exact hsB.owned_none.mp (Classical.byContradiction fun hn =>
      (Res.owned_ne.mp hn).elim (fun h => h (hsW l hl)) hns)
  -- `Step`'s split is the common rest's, with `L`'s side in the rest of the rest
  have hrot : rsum sB (rsum (W.st.cellsR m) (rsum rF₀ rO₀)) =
      rsum (W.st.cellsR m) (rsum rF₀ (rsum sB rO₀)) :=
    rsum_rot hsX1.1 hsX2.1
  obtain ⟨rfl, rfl⟩ := hsp.unique_cells (hsp₀.frame hsW hsX2.1.symm) (he.symm.trans hrot)
  -- the common rest after the step
  have hFs : FHeap.Disjoint rF'.heap sB.heap := (FHeap.disjoint_union_right.mp hsp'.2.1).1
  have hsC' : FHeap.Disjoint sB.heap (W.st.cellsR m').heap := disj_cellsAt hsW
  have hrot' : rsum (W.st.cellsR m') (rsum rF' (rsum sB rO₀)) =
      rsum sB (rsum (W.st.cellsR m') (rsum rF' rO₀)) :=
    (rsum_rot hsC' hFs.symm).symm
  have hsp₀' : W.Split G' m' rF' rO₀ := hsp'.unframe
  have hI₀' : W.Inv G' (rsum (W.st.cellsR m') (rsum rF' rO₀)) m' :=
    hWI'.unframe hsp₀' (hWI'.owns_split he' hsp')
  -- `L` is kept over the op at the word
  have hG : ∀ u, L.ph (G' u) = L.ph (G u) ∧ L.held (G' u) = L.held (G u) := fun u => by
    by_cases e : u = t
    · subst e; exact ⟨hlph, hlheld⟩
    · rw [hoth u e]; exact ⟨rfl, rfl⟩
  have hLR := lR_eq (W := W) hpost hx
  have hthr : m'.threads = m.threads := hr.threads
  have hpd : ∀ u, FHeap.Disjoint (L.part (G' u)).heap (L.held (G' u)).heap := fun u => by
    by_cases e : u = t
    case neg => rw [hoth u e]; exact hf.pdisj u
    rw [e, hlheld]
    by_cases hg : L.ph (G t) = .gone
    · rw [hf.idle t (by rw [hg]; rfl)]; exact fun _ => .inr rfl
    obtain ⟨hut, hju⟩ := hf.w.live t hg
    obtain ⟨rj, hrj, hsj⟩ := sepN_mem hk.held hut
    simp only [partOf, FLock.heldOf, hju, Bool.false_eq_true, ↓reduceIte] at hrj; subst hrj
    intro l
    by_cases hn : (L.held (G t)).heap l = none
    · exact .inr hn
    refine .inl ?_
    obtain ⟨rLM', hoM', -⟩ := hM'.rest
    have hO : (rsum (M.wordR m') (rsum rLM' rX')).heap l ≠ none := fun e => by
      rw [he', hrot'] at e
      refine hsj l hn ?_
      have hsn := (rsum_heap_none.mp (rsum_heap_none.mp (rsum_heap_none.mp e).2).2).1
      exact (rsum_heap_none.mp (rsum_heap_none.mp (hsB.heap_none.mp hsn)).2).2
    have h0 := hoM'.part_off (u := t) (by rw [hthr]; exact hut) hO
    have hj' : joinedB m' t = false := by rw [LockWord.joinedB_congr hthr]; exact hju
    simp only [FLock.own, hj', Bool.false_eq_true, ↓reduceIte] at h0
    rw [← W.pair.part]
    exact (rsum_heap_none.mp h0).1
  have hsC'' := hsB.symm.disj hsC'
  have hFs' := hsB.symm.disj hFs.symm
  have hxd : FHeap.Disjoint (rsum rL rH).heap (rsum (W.st.cellsR m') (rsum rF' rO₀)).heap :=
    FHeap.disjoint_union_right.mpr ⟨(FHeap.disjoint_union_left.mp hsC'').2,
      FHeap.disjoint_union_right.mpr ⟨(FHeap.disjoint_union_left.mp hFs').2,
        (FHeap.disjoint_union_right.mp (FHeap.disjoint_union_right.mp hk.xdisj).2).2⟩⟩
  have hxo : L.Off (rsum (W.st.cellsR m') (rsum rF' rO₀)).heap.erase :=
    LockWord.off_erase.mpr fun l hl => by
      have hsl : sB.heap l ≠ none := fun e =>
        LockWord.wordR_some hbL hl (rsum_heap_none.mp (hsB.heap_none.mp e)).1
      refine rsum_heap_none.mpr ⟨cellsAt_none fun hw => hsl (hsW l hw),
        rsum_heap_none.mpr ⟨(hFs l).resolve_right hsl, ?_⟩⟩
      exact (rsum_heap_none.mp (rsum_heap_none.mp (LockWord.off_erase.mp hk.xoff l hl)).2).2
  obtain ⟨hside, hk'⟩ := FLock.Pair.Keeps.wordStep hk hr hfs hsO hG
    (fun r h => by rw [hLR]; exact h) hpd hxd hxo
  have hrX' : rX' = rsum sB (rsum (W.st.cellsR m') (rsum rF' rO₀)) := by rw [he', hrot']
  exact ⟨sB, rL, rH, _, hrX', by rw [hside]; exact hsB, hk',
    hcl sB rL rH _ _ _ _ rfl hrX' hsB hk hk' hu hI₀' rfl rfl
      ⟨hpost, _, rF', rO₀, rfl, rfl, hsp₀, hsp₀'⟩⟩

/-- **The rwlock's invariant at the common rest over a step of either lock's code** (`Inv.lockStep`;
a client's `U₀` over `FLock.Fits.stable` of the outer mutex's view, `fitsM`, or of the semaphore's,
`fitsS`): the stepping lock `A`'s invariant has the other lock's side `sB` next to the common rest
`rX`, so `rX` owns no byte of `A`'s word, not even a share (`A`'s word is in `A`'s own rest:
`LockWord.off_owned_of_rest`). The places and the client parts stay, no thread ends and the
writer's hold of the outer mutex stays. -/
theorem Inv.otherStep {A : FLock γ} {G G' : ThreadId → γ} {sB rX : Res} {m m' : Mem}
    {t : ThreadId} (hA : A.Inv G (rsum sB rX) m) (hI : W.Inv G rX m) (hs : A.Step t m m')
    (hap : W.st.ApartL A.toLockWord)
    (hph : ∀ u, W.ph (G' u) = W.ph (G u)) (hx : ∀ u, W.x (G' u) = W.x (G u))
    (hM : ∀ u, M.ph (G' u) ≠ .gone → M.ph (G u) ≠ .gone)
    (hwm : ∀ u, (W.ph (G u)).isW = true → (M.ph (G' u)).held = true) : W.Inv G' rX m' := by
  have hbl : [A.HasWord] → A.b < m.blocks.size := by
    intro _; obtain ⟨blk, hb, -⟩ := hA.w.blk; exact (Array.getElem?_eq_some_iff.mp hb).1
  exact hI.lockStep hs hap (FLock.Inv.off_side hA) hbl hph hx hM hwm

/-- **The state word lies before both mutexes** (the layout: the word's 8 bytes at `p`, the
semaphore's mutex at `p + 16`, the outer mutex at `p + 32`): `Inv.otherStep`'s and `fitsM`'s
apartness. -/
theorem st_apart (W : FRw γ X Y M L C S) :
    W.st.ApartL L.toLockWord ∧ W.st.ApartL M.toLockWord := by
  have h1 : (W.st.o : Int) = W.p.off := congrArg Ptr.off W.ptr_st
  have h2 : S.p.off = W.p.off + 8 := congrArg Ptr.off W.ptr_s
  have h3 : (M.o : Int) = W.p.off + 32 := congrArg Ptr.off W.ptr_m
  have h4 : (L.o : Int) = S.p.off + 8 := congrArg Ptr.off S.ptr_l
  exact ⟨Or.inr (Or.inr (by omega)), Or.inr (Or.inr (by omega))⟩

/-! ## The readers' shares

`Inv.stepIn` asks that a step on a thread's own part reads a byte of the readers' heap only when
the thread is a reader (`hrd`). `FRw.Inv` does not say where the readers' shares are, and neither a
tick nor a `Step` fixes the stepping thread's new part, so a client's base states it by counting
(`Shares`): while a reader is in, each live thread's part holds exactly its place's fraction of
each cell of the readers' heap (none out of `rd`). The rest holds a positive share of the cell
then (`Inv.rest_share`), so the clause is kept over a change of one thread's ghost value beside
rests with the same shares (`Shares.keep`, by `FLock.Inv.share_keep`) and over a relabel that
keeps each part's share of it (`Shares.congr`). -/

/-- The outer mutex's resource holds no share (it is `emp`). -/
theorem mR_share (W : FRw γ X Y M L C S) (l : Zig.Loc) :
    ∀ G r, M.R G r → r.gh.share l = SCell.zero := fun G r hr => by
  rw [W.mR] at hr; rw [hr.2.2]; rfl

/-- The semaphore's mutex's resource holds no share: the count and the pool, which is empty or the
protected resource (`R_plain`). -/
theorem lR_share (W : FRw γ X Y M L C S) (l : Zig.Loc) :
    ∀ G r, L.R G r → r.gh.share l = SCell.zero := fun G r hr => by
  rw [S.R_cnt G] at hr
  obtain ⟨r₁, r₂, -, rfl, h1, h2⟩ := hr
  have e2 : r₂.gh = Ghost.unit := by
    by_cases h : RwPosted W.ph G
    · rw [W.pool_posted G h] at h2; exact (W.R_plain _ _ h2).2
    · rw [W.pool_idle G h] at h2; exact h2.2.2
  show (r₁.gh.share l).add (r₂.gh.share l) = SCell.zero
  rw [h1.2.2, e2, Ghost.unit_share, SCell.zero_add]

/-- **Each thread's part holds exactly its reader's fraction of the readers' heap** (section doc),
for a thread that is not joined (a joined thread's part is no resource: `FLock.own`). The part
alone: what a thread holds of the outer mutex has no share (`mR_share`,
`FLock.Inv.held_share`), so a relabel of a lock's place keeps the clause without the lock's
invariant. -/
def Shares (W : FRw γ X Y M L C S) (G : ThreadId → γ) (m : Mem) : Prop :=
  ∀ u q H, W.ph (G u) = .rd q H → ∀ l c, H l = some c → ∀ v, joinedB m v = false →
    (M.part (G v)).gh.share l = SCell.of c (W.ph (G v)).frac

/-- **With a reader in, the rest holds a positive share of each cell of its heap**: the free
resource is the share `1 - Σ q` of the readers' one heap (`FreeRes`'s third clause). -/
theorem Inv.rest_share {G : ThreadId → γ} {rX : Res} {m : Mem} {u : ThreadId} {q : Frac}
    {H : FHeap} {l : Zig.Loc} {c : FCell} (hI : W.Inv G rX m) (hu : W.ph (G u) = .rd q H)
    (hl : H l = some c) : 0 < (rX.gh.share l c).val := by
  have hn : W.nrd G m ≠ 0 := nrd_pos (hI.ex u (by rw [hu]; nofun)) (by rw [hu]; rfl)
  obtain ⟨rF, rO, rfl, -, -, hF, -⟩ := hI.rest
  obtain ⟨H', f, -, hf, -, rfl, hall⟩ :=
    hF.2.2 (not_busy_rd (fun v hv => hn (hI.wr v hv)) (fun v hv => hn (hI.rp v hv).1) hn) hn
  obtain ⟨rfl, -⟩ := hall u q H hu
  have e : (rsum (W.st.cellsR m) (rsum (shareRes H f) rO)).gh.share l =
      ((W.st.cellsR m).gh.share l).add (((Ghost.sharesOf H f).share l).add (rO.gh.share l)) := rfl
  rw [e]
  refine SCell.pos_add' _ (SCell.pos_add _ ?_)
  rw [Ghost.sharesOf_share, hl, Option.elim_some, SCell.of_self]
  exact hf

/-- **Only a reader's part holds a share of a byte of the readers' heap**. -/
theorem Shares.rd {G : ThreadId → γ} {m : Mem} (h : W.Shares G m) {u t : ThreadId} {q : Frac}
    {H : FHeap} {l : Zig.Loc} (hu : W.ph (G u) = .rd q H) (hl : H l ≠ none)
    (hj : joinedB m t = false) {c' : FCell} (hc' : 0 < ((M.part (G t)).gh.share l c').val) :
    (W.ph (G t)).isRd = true := by
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hl
  rw [h u q H hu l c hc t hj] at hc'
  refine Classical.byContradiction fun hn => ?_
  have hf : (W.ph (G t)).frac = Frac.zero := by
    cases e : W.ph (G t) <;> first | rfl | (rw [e] at hn; exact absurd rfl hn)
  rw [hf, SCell.of_zero, SCell.zero_val] at hc'
  exact absurd hc' (by decide)

/-- **`Inv.stepIn`'s `hrd` from the shares** (`Shares.rd`): the step reads only shared bytes of
the running thread's part and the resource `rh` it holds of the stepping lock (`hsub`: its read
frame `hR`, as `FLock.PartStep`'s and `FSem.Move.hold`'s steps take it), the thread is not
joined, and what it holds of the lock has no share (`hheld`: from the lock's invariant,
`FLock.Inv.held_share`). -/
theorem Shares.hrd {G : ThreadId → γ} {m : Mem} (h : W.Shares G m) {hR : Heap} {rh : Res}
    (hj : joinedB m m.current = false) (hheld : ∀ l, rh.gh.share l = SCell.zero)
    (hsub : ∀ l, hR l ≠ none → (rsum (M.part (G m.current)) rh).shared l ≠ none) :
    ∀ u q H l, W.ph (G u) = .rd q H → H l ≠ none → hR l ≠ none →
      (W.ph (G m.current)).isRd = true := fun u q H l hu hl hr => by
  obtain ⟨-, -, c', hc'⟩ := Res.shared_ne.mp (hsub l hr)
  have e : (rsum (M.part (G m.current)) rh).gh.share l =
      ((M.part (G m.current)).gh.share l).add (rh.gh.share l) := rfl
  rw [e, hheld l, SCell.add_zero] at hc'
  exact h.rd hu hl hj hc'

/-- **The shares over a relabel**: the rwlock's places stay, no joined thread comes back, and
each part holds the same share of every byte (a lock's place or held resource changes, the
memory steps in a lock's code). -/
theorem Shares.congr {G G' : ThreadId → γ} {m m' : Mem} (h : W.Shares G m)
    (hph : ∀ u, W.ph (G' u) = W.ph (G u)) (hj : ∀ v, joinedB m' v = false → joinedB m v = false)
    (hpart : ∀ v l, (M.part (G' v)).gh.share l = (M.part (G v)).gh.share l) : W.Shares G' m' :=
  fun u q H hu l c hl v hv => by
    rw [hpart, hph v]; exact h u q H (by rw [← hph u]; exact hu) l c hl v (hj v hv)

/-- **The shares over a change of one thread's ghost value beside rests with the same shares**
(a tick, a step on its own part): the outer mutex's invariant holds before and after it at rests
`rXM` and `rXM'` with the same shares (one rest in the outer mutex's view; in the semaphore's the
common rest beside the semaphore's mutex's side, which holds no share:
`FLock.Keeps.side_share`), which hold a positive share of each cell of the readers' heap
(`Inv.rest_share` at the common rest), and `t`'s place stays (`FLock.Inv.share_keep`). -/
theorem Shares.keep {G G' : ThreadId → γ} {rXM rXM' : Res} {m m' : Mem} {t : ThreadId}
    (h : W.Shares G m) (hM : M.Inv G rXM m) (hM' : M.Inv G' rXM' m')
    (hX : ∀ l, rXM'.gh.share l = rXM.gh.share l)
    (hpos : ∀ u q H l c, W.ph (G u) = .rd q H → H l = some c → 0 < (rXM.gh.share l c).val)
    (hth : m'.threads = m.threads) (ht : t < m.threads.size) (hoth : ∀ u, u ≠ t → G' u = G u)
    (hph : W.ph (G' t) = W.ph (G t)) : W.Shares G' m' := by
  have hph' : ∀ u, W.ph (G' u) = W.ph (G u) := fun u => by
    by_cases e : u = t
    · rw [e, hph]
    · rw [hoth u e]
  intro u q H hu l c hl v hv
  rw [hph' u] at hu
  have hj : joinedB m v = false := by rw [← LockWord.joinedB_congr hth]; exact hv
  rw [hph' v, ← h u q H hu l c hl v hj]
  by_cases e : v = t
  · rw [← hM'.own_share (mR_share W l) hv, ← hM.own_share (mR_share W l) hj, e]
    exact hM.share_keep hM' hth ht hoth (mR_share W l) (hX l) (hpos u q H l c hu hl)
  · rw [hoth v e]

/-- **The free resource with a reader in** (`FreeRes`'s third clause at the reader's heap): the
share `1 - Σ q` of the readers' one heap, which has `R`. -/
theorem FreeRes.ofRd {G : ThreadId → γ} {rX rF : Res} {m : Mem} {u : ThreadId} {q : Frac}
    {H : FHeap} (hI : W.Inv G rX m) (hF : W.FreeRes G m rF) (hu : W.ph (G u) = .rd q H) :
    ∃ f : Frac, 0 < f.val ∧ f.val + W.fsum G m = 1 ∧ rF = shareRes H f ∧
      W.R (W.xs G) ⟨H, Know.none, Ghost.unit⟩ ∧ ∀ v q' H', W.ph (G v) = .rd q' H' → H' = H := by
  have hn : W.nrd G m ≠ 0 := nrd_pos (hI.ex u (by rw [hu]; nofun)) (by rw [hu]; rfl)
  obtain ⟨H', f, hR, hf, hsum, rfl, hall⟩ :=
    hF.2.2 (not_busy_rd (fun v hv => hn (hI.wr v hv)) (fun v hv => hn (hI.rp v hv).1) hn) hn
  obtain ⟨rfl, -⟩ := hall u q H hu
  exact ⟨f, hf, hsum, rfl, hR, fun v q' H' hv => (hall v q' H' hv).1⟩

/-- The rest's share of a byte of the readers' heap: the free resource's and the rest of the
rest's (the word's cells hold no share). -/
theorem rest_share_rd (W : FRw γ X Y M L C S) (m : Mem) (rO : Res) {H : FHeap} (f : Frac)
    {l : Zig.Loc} {c : FCell} (hl : H l = some c) :
    (rsum (W.st.cellsR m) (rsum (shareRes H f) rO)).gh.share l =
      (SCell.of c f).add (rO.gh.share l) := by
  have e : (rsum (W.st.cellsR m) (rsum (shareRes H f) rO)).gh.share l =
      (SCell.zero).add (((Ghost.sharesOf H f).share l).add (rO.gh.share l)) := rfl
  rw [e, SCell.zero_add, Ghost.sharesOf_share, hl, Option.elim_some]

/-- **The shares over a step of the rwlock's own code** (`Step`): `t` is not on the outer mutex's
lock path, so it exists, and it comes to `rd` only from `out` (`Step`'s two clauses of the place).
With a reader of the same heap before the step, the other parts keep their shares and `t`'s part
and the rest hold together what they held (`FLock.Inv.share_sum`), the rest the free share
`1 - Σ q` before and after. With none, `t` is the first reader: the rest held the heap's bytes as
cells (`R_fixed`: the free resource's domain is the reader's heap's), so no other part holds a
share of them (`FLock.Inv.share_zero_of_cell`) and `t`'s part and the rest hold all of each
(`FLock.Inv.share_of_cell`), the rest of the rest none (`FLock.Inv.rest_zero_of_cell`). -/
theorem Shares.step {t : ThreadId} {G G' : ThreadId → γ} {rX rX' : Res} {m m' : Mem}
    (h : W.Shares G m) (hs : W.Step t G rX m G' rX' m') : W.Shares G' m' := by
  obtain ⟨hM, hI, hM', hI', -, ⟨-, hfs⟩, hoth, hx, -, -, -, -, -, -, hmt, hrd, hpost, rF, rF', rO,
    rfl, rfl, hsp, hsp'⟩ := hs
  have hth := (hfs (fun _ => none) fun _ _ => rfl).threads
  have ht : t < m.threads.size := (hM.ht (not_gone hmt)).1
  have hxs : W.xs G' = W.xs G := funext hx
  intro u q H hu l c hl v hv
  have hj : joinedB m v = false := by rw [← LockWord.joinedB_congr hth]; exact hv
  obtain ⟨f', -, hsum', rfl, hR', hall'⟩ := FreeRes.ofRd hI' hsp'.2.2 hu
  rw [fsum_threads hth] at hsum'
  have hfr : W.fsum G' m + (W.ph (G t)).frac.val = W.fsum G m + (W.ph (G' t)).frac.val :=
    ftot_upd (f := fun u => (W.ph (G' u)).frac) (g := fun u => (W.ph (G u)).frac)
      (fun u e => by simp only [hoth u e]) ht
  have hpos' := hI'.rest_share hu hl
  by_cases hpre : ∃ u₀ q₀, W.ph (G u₀) = .rd q₀ H
  · -- a reader of the heap before the step
    obtain ⟨u₀, q₀, hu₀⟩ := hpre
    have hsh := h u₀ q₀ H hu₀ l c hl
    by_cases e : v = t
    · rw [e] at hv hj ⊢
      have key := hM.share_sum hM' hth ht hoth (mR_share W l)
        (SCell.pos_add' _ (hI.rest_share hu₀ hl)) (SCell.pos_add' _ hpos')
      obtain ⟨f, -, hsum, rfl, -, -⟩ := FreeRes.ofRd hI hsp.2.2 hu₀
      rw [hM'.own_share (mR_share W l) hv, hM.own_share (mR_share W l) hj, hsh t hj,
        rest_share_rd W m' rO f' hl, rest_share_rd W m rO f hl] at key
      refine SCell.ext fun x => ?_
      have e := congrArg (fun s : SCell => (s x).val) key
      simp only [SCell.add_val] at e
      by_cases hxc : x = c
      · rw [hxc] at e ⊢
        simp only [SCell.of_self] at e ⊢
        grind
      · simp only [SCell.of_ne _ hxc] at e ⊢
        grind
    · rw [hoth v e]; exact hsh v hj
  · -- none: `t` is the first reader
    obtain rfl : u = t := Classical.byContradiction fun e =>
      hpre ⟨u, q, by rw [← hoth u e]; exact hu⟩
    have hout : W.ph (G u) = .out := (hrd q H hu).resolve_left fun e => hpre ⟨u, q, e⟩
    have hnr : ∀ w q₁ H₁, W.ph (G w) ≠ .rd q₁ H₁ := fun w q₁ H₁ e => by
      have hw : w ≠ u := fun e' => by rw [e', hout] at e; cases e
      exact hpre ⟨w, q₁, by rw [e, hall' w q₁ H₁ (by rw [hoth w hw]; exact e)]⟩
    have hnr' : ∀ w, (W.ph (G w)).isRd = false := fun w => by
      cases e : W.ph (G w) <;> first | rfl | exact absurd e (hnr w _ _)
    have hn' : W.nrd G' m' ≠ 0 := nrd_pos (hI'.ex u (by rw [hu]; nofun)) (by rw [hu]; rfl)
    have hnb : ¬ W.Busy G := by
      rintro (⟨w, hw⟩ | ⟨w, hw⟩ | hp)
      · have hwu : w ≠ u := fun e => by rw [e, hout] at hw; cases hw
        exact hn' (hI'.wr w (by rw [hoth w hwu]; exact hw))
      · have hwu : w ≠ u := fun e => by rw [e, hout] at hw; cases hw
        exact hn' (hI'.rp w (by rw [hoth w hwu]; exact hw)).1
      · have := (hpost.mpr hp).2.1 u
        rw [hu] at this; cases this
    have hR := hsp.2.2.2.1 hnb (nrd_noRd hnr')
    obtain ⟨hk, hg⟩ := W.R_plain _ _ hR
    have hFl : rF.heap l ≠ none := fun e => by
      obtain ⟨Hf, kf, gf⟩ := rF
      dsimp only at hk hg e
      subst hk hg
      have hd := W.R_fixed (W.xs G) Hf H hR (hxs ▸ hR') l
      rw [e, hl] at hd; cases hd
    have hXl : (rsum (W.st.cellsR m) (rsum rF rO)).heap l ≠ none := fun e =>
      hFl (rsum_heap_none.mp (rsum_heap_none.mp e).2).1
    rw [← hM'.own_share (mR_share W l) hv]
    by_cases e : v = u
    · rw [e] at hv ⊢
      have key := hM.share_of_cell hM' hth ht hoth (mR_share W l) hXl (SCell.pos_add' _ hpos')
      have hz : (SCell.zero).add ((rF.gh.share l).add (rO.gh.share l)) = SCell.zero :=
        hM.rest_zero_of_cell ht hXl
      rw [rest_share_rd W m' rO f' hl, (SCell.add_eq_zero (SCell.add_eq_zero hz).2).2,
        SCell.add_zero] at key
      have h0 : W.fsum G m = 0 := fsum_noRd hnr'
      rw [hout, hu, h0] at hfr
      rw [hu]
      refine SCell.ext fun x => ?_
      have e := congrArg (fun s : SCell => (s x).val) key
      simp only [SCell.add_val] at e
      have h1 : Frac.one.val = 1 := rfl
      have h2 : (RwPh.out).frac.val = 0 := rfl
      have h3 : (RwPh.rd q H).frac = q := rfl
      rw [h2, h3] at hfr
      rw [h3]
      by_cases hxc : x = c
      · rw [hxc] at e ⊢
        simp only [SCell.of_self] at e ⊢
        grind
      · simp only [SCell.of_ne _ hxc] at e ⊢
        grind
    · have hf0 : (W.ph (G v)).frac = Frac.zero := by
        cases e' : W.ph (G v) <;> first | rfl | exact absurd e' (hnr v _ _)
      rw [hM'.own_share (mR_share W l) hv, hoth v e, hf0, SCell.of_zero,
        ← hM.own_share (mR_share W l) hj]
      by_cases hvs : v < m.threads.size
      · exact hM.share_zero_of_cell hvs hXl
      · exact hM.own_outside (Nat.le_of_not_lt hvs)

/-! ## The outer mutex's view -/

variable {Tgt : Type} {P : Proto Tgt γ} {U₀ : (ThreadId → γ) → Res → Mem → Prop} {okM : γ → Prop}

/-- **The outer mutex's view of the two-lock product** (module doc; `FRw.Fits.m`):
`FLock.Pair.fits` at the rwlock's primitive, where the outer mutex's code runs at `L`'s `away` and
the rwlock's calm places. The client gives its base `U₀`'s obligations at the common rest
(`stable` at a calm place, `atStop`, `step` as `FLock.Pair.StepKeeps`,
`kstep` with `U_step`'s facts, `holdLive`), that `U₀` keeps the rwlock's invariant (`hsub`), the
laws of the rwlock's and the semaphore's places next to `M` (`lph` … `set_part`) and of `okM`. -/
theorem fitsM
    (inv : ∀ G m, P.inv G m ↔ ∃ rX, M.Inv G rX m ∧ FLock.Pair.U L U₀ G rX m)
    (fin : ∀ g, P.fin g → M.ph g = .gone) (joins : ∀ g, P.joins g → M.ph g = .out)
    (kfin : ∀ g, P.fin g → W.ph g = .out ∧ S.place.ph g = (.out, .out))
    (kjoins : ∀ g, P.joins g → W.ph g = .out ∧ S.place.ph g = (.out, .out))
    (okM_set : ∀ g a, okM (W.set g a) ↔ okM g) (okM_m : ∀ g p h, okM (M.set g p h) ↔ okM g)
    (okM_part : ∀ g r, okM (M.setPart g r) ↔ okM g)
    (stable : ∀ G rL rH rX m m' t p h, okM (G t) → L.ph (G t) = .away →
      W.prim.calm (W.place.ph (G t)) → (M.ph (G t)).next p = true →
      (M.ph (G t) = .out → W.prim.enter (W.place.ph (G t))) →
      M.Inv G (rsum (FLock.side L m rL rH) rX) m → L.Keeps G m rL rH rX → U₀ G rX m →
      M.Step t m m' → (M.ph (G t) = .holds → p ≠ .holds → M.Before m' (m.clocks[t]!)) →
      M.Transfer G (rsum (FLock.side L m rL rH) rX) m m' t p h →
      U₀ (upd G t (M.set (G t) p h)) rX m')
    (atStop : ∀ G rX m t, t < m.threads.size → U₀ G rX m → U₀ G rX { m with current := t })
    (step : FLock.Pair.StepKeeps M L U₀)
    (hsub : ∀ G rX m, U₀ G rX m → W.Inv G rX m)
    (lph : ∀ g p, M.ph (W.place.set g p) = M.ph g)
    (lpart : ∀ g p, M.part (W.place.set g p) = M.part g)
    (lheld : ∀ g p, M.held (W.place.set g p) = M.held g)
    (ph_l : ∀ g q h, W.place.ph (M.set g q h) = W.place.ph g)
    (set_l : ∀ g p q h, W.place.set (M.set g q h) p = M.set (W.place.set g p) q h)
    (ph_part : ∀ g r, W.place.ph (M.setPart g r) = W.place.ph g)
    (set_part : ∀ g p r, W.place.set (M.setPart g r) p = M.setPart (W.place.set g p) r)
    (kstep : ∀ t G G' rX rX' m m' sB rL rH rX₀ rX₀' rY rY', W.Step t G rX m G' rX' m' →
      rX = rsum sB rX₀ → rX' = rsum sB rX₀' → Res.Sim sB (FLock.side L m rL rH) →
      L.Keeps G m rL rH rX₀ → L.Keeps G' m' rL rH rX₀' → U₀ G rX₀ m → W.Inv G' rX₀' m' →
      rX₀ = rsum (W.st.cellsR m) rY → rX₀' = rsum (W.st.cellsR m') rY' →
      W.Moves G m rY G' m' rY' → U₀ G' rX₀' m')
    (holdLive : ∀ G rX m v, M.Inv G rX m → FLock.Pair.U L U₀ G rX m → M.ph (G v) = .holdsAway →
      P.Live v G m) :
    M.Fits W.prim P (FLock.Pair.U L U₀)
      (fun g => okM g ∧ L.ph g = .away ∧ W.prim.calm (W.place.ph g)) :=
  W.pair.fits inv fin joins
    (fun g p h => by rw [okM_m, W.pair.ph_ab, ph_l])
    (fun g r => by rw [okM_part, ph_part, W.pair.setPart, L.ph_setPart])
    (fun _ _ _ _ _ hok _ _ _ _ => .inl hok.2.1)
    (fun G rL rH rX m m' t p h hok hn hen hi hk hu hs hb htr =>
      stable G rL rH rX m m' t p h hok.1 hok.2.1 hok.2.2 hn hen hi hk hu hs hb htr)
    atStop step
    (.of_R fun _ => by rw [W.mR]; exact .emp)
    (fun g h => Prod.ext (kfin g h).1 (kfin g h).2)
    (fun g h => Prod.ext (kjoins g h).1 (kjoins g h).2)
    (fun G _ _ _ rX m hsB hk hu => (hsub G rX m hu).frame (hsB.disj hk.side_disj))
    (st_apart W).2 lph lpart lheld
    (fun G t p r h => by rw [W.mR] at h ⊢; exact h)
    ph_l set_l ph_part set_part (fun i => nomatch i) (fun i => nomatch i)
    (fun g p q hp hq => by
      show (okM (W.set (S.place.set g p.2) p.1) ∧ L.ph (W.set (S.place.set g p.2) p.1) = .away ∧
          W.prim.calm (W.place.ph (W.place.set g p))) ↔
        (okM (W.set (S.place.set g q.2) q.1) ∧ L.ph (W.set (S.place.set g q.2) q.1) = .away ∧
          W.prim.calm (W.place.ph (W.place.set g q)))
      rw [W.place.ph_set, W.place.ph_set, hp.2, hq.2, okM_set, okM_set, W.lph, W.lph]
      exact ⟨fun h => ⟨h.1, h.2.1, hq⟩, fun h => ⟨h.1, h.2.1, hp⟩⟩)
    (fun t G rX m G' rX' m' hs hU => U_step hs hU hsub fun sB rL rH rX₀ rX₀' rY rY' =>
      kstep t G G' rX rX' m m' sB rL rH rX₀ rX₀' rY rY' hs)
    holdLive

/-! ## The semaphore's view -/

/-- **The condition's words lie between the semaphore's mutex and the outer mutex** (the layout:
the mutex at `p + 16`, the condition's state and epoch at `p + 20` and `p + 24`, the outer mutex
at `p + 32`). -/
theorem c_apart (W : FRw γ X Y M L C S) : ∀ Wd : Word 32 4, (Wd = C.S ∨ Wd = C.Ep) →
    Wd.ApartL L.toLockWord ∧ Wd.ApartL M.toLockWord := by
  have h1 : (C.S.o : Int) = S.p.off + 12 := congrArg Ptr.off S.ptr_c
  have h2 : S.p.off = W.p.off + 8 := congrArg Ptr.off W.ptr_s
  have h3 : (M.o : Int) = W.p.off + 32 := congrArg Ptr.off W.ptr_m
  have h4 : (L.o : Int) = S.p.off + 8 := congrArg Ptr.off S.ptr_l
  have h5 := C.ep_o
  rintro Wd (rfl | rfl) <;> exact ⟨Or.inr (Or.inl (by omega)), Or.inr (Or.inr (by omega))⟩

/-- **The condition's epoch and the outer mutex have other futex keys in every memory** (the
layout: one block, at `p + 24` and `p + 32`; `Mem.wordKey_ne_off`). -/
theorem ep_key_ne (W : FRw γ X Y M L C S) (m : Mem) : C.Ep.key m ≠ M.key m := by
  have b1 : some C.S.b = S.p.block := congrArg Ptr.block S.ptr_c
  have b2 : S.p.block = W.p.block := by rw [W.ptr_s]; rfl
  have b3 : some M.b = W.p.block := congrArg Ptr.block W.ptr_m
  have hb : C.Ep.b = M.b := Option.some.inj (by rw [C.ep_b, b1, b2, ← b3])
  have h1 : (C.S.o : Int) = S.p.off + 12 := congrArg Ptr.off S.ptr_c
  have h2 : S.p.off = W.p.off + 8 := congrArg Ptr.off W.ptr_s
  have h3 : (M.o : Int) = W.p.off + 32 := congrArg Ptr.off W.ptr_m
  have h5 := C.ep_o
  have := W.hasWord
  rw [M.key_eq]
  show m.wordKey C.Ep.b C.Ep.o ≠ m.wordKey M.b M.o
  rw [hb]
  exact Mem.wordKey_ne_off (by omega) (by omega) (by omega) _ _

/-- **The condition's words lie after the state word** (the layout: the state word's 8 bytes at
`p`, the condition's state and epoch at `p + 20` and `p + 24`). -/
theorem st_c_apart (W : FRw γ X Y M L C S) : ∀ Wd : Word 32 4, (Wd = C.S ∨ Wd = C.Ep) →
    ∀ l, Wd.In l → ¬ W.st.In l := by
  have h1 : (W.st.o : Int) = W.p.off := congrArg Ptr.off W.ptr_st
  have h2 : (C.S.o : Int) = S.p.off + 12 := congrArg Ptr.off S.ptr_c
  have h3 : S.p.off = W.p.off + 8 := congrArg Ptr.off W.ptr_s
  have h4 := C.ep_o
  rintro Wd (rfl | rfl) l hl <;> exact W.st.notIn_apart (.inr (.inl (by omega))) hl

/-- The condition's words are in the state word's block (the layout: one block at `p`). -/
theorem c_blk (W : FRw γ X Y M L C S) : ∀ Wd : Word 32 4, (Wd = C.S ∨ Wd = C.Ep) →
    Wd.b = W.st.b := by
  have b1 : some C.S.b = S.p.block := congrArg Ptr.block S.ptr_c
  have b2 : S.p.block = W.p.block := by rw [W.ptr_s]; rfl
  have b3 : some W.st.b = W.p.block := congrArg Ptr.block W.ptr_st
  have hb : C.S.b = W.st.b := Option.some.inj (by rw [b1, b2, ← b3])
  rintro Wd (rfl | rfl)
  · exact hb
  · rw [C.ep_b]; exact hb

/-- **The invariant over a step of the condition's code at one of its words** (`FCond.MStep`: an
op at the word, the futex wait's sleep at the epoch, a futex wait's return, a futex wake): an op
is a native step at a word apart from the state word (`Inv.wordStep`, `st_c_apart`), where no
resource with `R` has a cell (`hRoff`), and the rest reads only the memory's heap, clocks and
footprint (`Inv.queue`). The rest's bytes are live (`hbl`). -/
theorem Inv.mstep {Wd : Word 32 4} {t : ThreadId} {G : ThreadId → γ} {rX : Res} {m m' : Mem}
    (hI : W.Inv G rX m) (hs : C.MStep Wd t m m') (hWd : Wd = C.S ∨ Wd = C.Ep)
    (hRoff : ∀ xs r l, W.R xs r → (C.S.In l ∨ C.Ep.In l) → r.heap l = none)
    (hbl : ∀ l, rX.owned l ≠ none → m.heap l ≠ none) : W.Inv G rX m' := by
  have hI₀ : W.Inv G rX { m with current := t } := hI.queue t m.waiters m.woken
  -- an op at a word `V` of the condition's, from `{ m with current := t }`
  have hrun : ∀ (V : Word 32 4) (M : Mem), (V = C.S ∨ V = C.Ep) →
      RestStep V.In { m with current := t } M →
      (∀ hF : Heap, (∀ l, V.In l → hF l = none) → FStepIn hF { m with current := t } M) →
      W.Inv G rX M := fun V _ hV hr hf =>
    hI₀.wordStep hr hf (st_c_apart W V hV)
      (fun xs r l h hl => hRoff xs r l h (FCond.in_words hV hl))
      hbl (fun _ => rfl) (fun _ => rfl) (fun _ h => h) hI.wm
  cases hs with
  | same => exact hI
  | op hw hc hop hcs _ =>
    exact hrun _ _ hWd (Word.actualRun_rest hw (.self hc hcs) hc hop) fun _ h0 =>
      Word.actualRun_fstep hw (.self hc hcs) hc (fun _ h1 h2 => h0 _ ⟨rfl, h1, h2⟩) hop
  | @sleep M hw hc hM _ _ =>
    subst hM
    exact (hrun _ _ (.inr rfl) (Word.record_rest hw hc).kernelCompare fun _ h0 =>
      Word.compare_fstep hw hc fun _ h1 h2 => h0 _ ⟨rfl, h1, h2⟩).queue _ _ _
  | woken => exact hI.queue _ _ _
  | resume => exact hI.queue _ _ _
  | queue _ => exact hI.queue _ _ _
  | expire _ => exact hI.queue _ _ _
  | wake c cs h => obtain rfl := Proto.modify_ok h; exact hI.queue _ _ _

/-- **The invariant at the rest after a step of the semaphore's code** (`FCond.StepRest`), given
the invariant after the step at every rest within the rest before it (`hst`): at the same rest,
or at the rest beside the word's cells (`Inv.dropCells`), which then takes the new cells
(`Inv.frame`). -/
theorem Inv.stepRest {G G' : ThreadId → γ} {rX₀ rX₀' : Res} {m m' : Mem} (hI : W.Inv G rX₀ m)
    (hsh : C.StepRest m m' rX₀ rX₀')
    (hRoff : ∀ xs r l, W.R xs r → (C.S.In l ∨ C.Ep.In l) → r.heap l = none)
    (hst : ∀ rZ, W.Inv G rZ m → (∀ l, rZ.owned l ≠ none → rX₀.owned l ≠ none) →
      (∀ l, rZ.heap l ≠ none → rX₀.heap l ≠ none) → W.Inv G' rZ m') : W.Inv G' rX₀' m' := by
  rcases hsh with rfl | ⟨Wd, rY, hWd, rfl, rfl, hY⟩
  · exact hst _ hI (fun _ h => h) fun _ h => h
  · have hI₁ := hst rY
      (hI.dropCells hY (st_c_apart W Wd hWd) fun xs r l h hl =>
        hRoff xs r l h (FCond.in_words hWd hl))
      (fun l h => (Res.owned_sep rfl rfl).mpr (.inr h))
      fun l h e => h (rsum_heap_none.mp e).2
    exact hI₁.frame (disj_cellsAt hY).symm

/-- **The frame of a step of the rwlock's own code**: every byte but the state word's, which the
step keeps (`Step`'s `RestStep` and `FStepIn`). -/
theorem Step.frame {t : ThreadId} {G G' : ThreadId → γ} {rX rX' : Res} {m m' : Mem}
    (hs : W.Step t G rX m G' rX' m') :
    ∃ hF : Heap, FStepIn hF m m' ∧ ∀ l, ¬ W.st.In l → hF l = m.heap l ∧ m'.heap l = m.heap l := by
  obtain ⟨-, -, -, -, -, ⟨hr, hfs⟩, -⟩ := hs
  exact ⟨fun l => if W.st.In l then none else m.heap l,
    hfs _ fun l hl => by simp only [hl, ↓reduceIte],
    fun l hl => ⟨by simp only [hl, ↓reduceIte], hr.heap l hl⟩⟩

/-- **The rwlock's own steps keep the semaphore's primitive's rest** (`FSem.prim`'s `Sub` at the
common rest, which a client's `U₀` keeps for `fitsS`; the `kstep` of `fitsM`): the step is a
thread's out of the condition's and the semaphore's code (`Step`), an `FStepIn` in the frame of
every byte but the state word's (`FSem.Sub.fstepOut`; the condition's words and the semaphore's
mutex's word are apart from it: `st_c_apart`, `st_apart`), with the count kept
(`cnt_posted`/`cnt_idle`). The common rest is the state word's cells, the free resource and the
rest of the rest (`Moves`), and the free resource has no cell of the condition's words when no
resource with `R` has one (`hRoff`, the client's: the protected resource is off the semaphore's
words). -/
theorem semSub_step {P : ThreadId → LPh} {t : ThreadId} {G G' : ThreadId → γ}
    {rX rX' rX₀ rX₀' rY rY' : Res} {m m' : Mem} (hs : W.Step t G rX m G' rX' m')
    (hsub : S.prim.Sub G rX₀ m) (hLw : L.WInv P m)
    (hRoff : ∀ xs r l, W.R xs r → (C.S.In l ∨ C.Ep.In l) → r.heap l = none)
    (he : rX₀ = rsum (W.st.cellsR m) rY) (he' : rX₀' = rsum (W.st.cellsR m') rY')
    (hmv : W.Moves G m rY G' m' rY') : S.prim.Sub G' rX₀' m' := by
  obtain ⟨hF, hfs, hFm⟩ := hs.frame
  obtain ⟨-, -, -, -, -, -, hoth, -, -, -, hlph, -, hspe, hsp, -, -, hpost, -⟩ := hs
  obtain ⟨-, rF, rF', rO, rfl, rfl, ⟨-, -, hFR⟩, ⟨-, -, hFR'⟩⟩ := hmv
  subst he he'
  have hG : G' = upd G t (G' t) := funext fun u => by
    by_cases e : u = t
    · rw [e, upd_self]
    · rw [upd_ne _ _ e, hoth u e]
  have hap := st_c_apart W
  have hpv : S.cnt (upd G t (G' t)) = S.cnt G := by
    rw [← hG]
    by_cases hp : RwPosted W.ph G
    · rw [W.cnt_posted _ hp, W.cnt_posted _ (hpost.mpr hp)]
    · rw [W.cnt_idle _ hp, W.cnt_idle _ fun h => hp (hpost.mp h)]
  -- the free resources have no cell of the condition's words
  have hoff : ∀ {rF : Res} {G : ThreadId → γ} {m : Mem}, W.FreeRes G m rF →
      ∀ Wd, (Wd = C.S ∨ Wd = C.Ep) → ∀ l, Wd.In l →
        (rsum (W.st.cellsR m) rF).heap l = none := fun hf Wd hW l hl =>
    rsum_heap_none.mpr ⟨cellsAt_none (hap Wd hW l hl), hf.heap_none fun xs r h =>
      hRoff xs r l h (FCond.in_words hW hl)⟩
  have hsub' : S.prim.Sub G (rsum (rsum (W.st.cellsR m) rF) rO) m := by
    rw [rsum_assoc]; exact hsub
  rw [hG, ← rsum_assoc]
  have := S.hasWord
  exact FSem.Sub.fstepOut hsub' hfs hLw
    (fun Wd hW l hl => by rw [(hFm l (hap Wd hW l hl)).1]; exact (hsub.1.2 Wd hW).1.cellIn hl)
    (fun x h1 h2 => by
      rw [(hFm _ fun h => (st_apart W).1.not_in h ⟨rfl, h1, h2, ‹_›⟩).1]; exact hLw.blk.cell h1 h2)
    (fun Wd hW l hl => (hFm l (hap Wd hW l hl)).2) (hoff hFR) (hoff hFR') hsp (hspe.trans hsp)
    hlph hpv

/-- The semaphore's mutex protects the count and the pool, without partial shares. -/
theorem lR_unshared (W : FRw γ X Y M L C S) (G : ThreadId → γ) : (L.R G).Unshared := by
  rw [S.R_cnt G]
  refine (FAssn.Unshared.up _).sep ?_
  by_cases h : RwPosted W.ph G
  · rw [W.pool_posted G h]; exact FAssn.Unshared.of_gh fun r hr => (W.R_plain _ r hr).2
  · rw [W.pool_idle G h]; exact FAssn.Unshared.emp

/-- **The semaphore's view of the two-lock product** (module doc; `FRw.Fits.s`):
`FLock.Pair.fits` at the semaphore's primitive in the semaphore's mutex's view, where the
semaphore's code runs `away` from the outer mutex or holding it at `holdsAway`
(`FLock.Pair.U_semStep` for the semaphore's steps). The outer mutex protects nothing, so its side
owns only its word, apart from the condition's (`c_apart`), and its key is not the epoch's
(`ep_key_ne`). The client gives its base `U₀`'s obligations at the common rest (`stable`,
`atStop`, `step` as `FLock.Pair.StepKeeps`, `kstep`, `holdLive`, the window), where
`U₀` keeps the condition and the semaphore (`hsub`), that a waiter of the condition is `away` from
the outer mutex or holds it at `holdsAway` with the epoch in its nest (`hsleep`), the laws of the
semaphore's places next to `L` and `M`, and of `okS`. -/
theorem fitsS (W : FRw γ X Y M L C S) {okS : γ → Prop}
    (inv : ∀ G m, P.inv G m ↔ ∃ rX, M.Inv G rX m ∧ FLock.Pair.U L U₀ G rX m)
    (fin : ∀ g, P.fin g → L.ph g = .gone) (joins : ∀ g, P.joins g → L.ph g = .out)
    (kfin : ∀ g, P.fin g → S.place.ph g = (.out, .out))
    (kjoins : ∀ g, P.joins g → S.place.ph g = (.out, .out))
    (okS_l : ∀ g p h, okS (L.set g p h) ↔ okS g) (okS_lpart : ∀ g r, okS (L.setPart g r) ↔ okS g)
    (okS_s : ∀ g, okS g → S.ph g = .out ∨ S.ph g = .wt)
    (okS_calm : ∀ g p q, S.prim.calm p → S.prim.calm q →
      (okS (S.place.set g p) ↔ okS (S.place.set g q)))
    (hnM : M.nest L.ptr)
    (stable : ∀ G rL rH rX m m' t p h, okS (G t) →
      (M.ph (G t) = .away ∨ M.ph (G t) = .holdsAway) → (L.ph (G t)).next p = true →
      L.Inv G (rsum (FLock.side M m rL rH) rX) m → M.Keeps G m rL rH rX → U₀ G rX m →
      L.Step t m m' → (L.ph (G t) = .holds → p ≠ .holds → L.Before m' (m.clocks[t]!)) →
      L.Transfer G (rsum (FLock.side M m rL rH) rX) m m' t p h →
      U₀ (upd G t (L.set (G t) p h)) rX m')
    (atStop : ∀ G rX m t, t < m.threads.size → U₀ G rX m → U₀ G rX { m with current := t })
    (step : FLock.Pair.StepKeeps L M U₀)
    (hsub : ∀ G rX m, U₀ G rX m → (C.prim L).Sub G rX m ∧ S.Inv G m)
    (lph : ∀ g q, L.ph (S.place.set g q) = L.ph g)
    (lpart : ∀ g q, L.part (S.place.set g q) = L.part g)
    (lheld : ∀ g q, L.held (S.place.set g q) = L.held g)
    (lR : ∀ G t q r, L.R G r → L.R (upd G t (S.place.set (G t) q)) r)
    (ph_l : ∀ g q h, S.place.ph (L.set g q h) = S.place.ph g)
    (set_l : ∀ g p q h, S.place.set (L.set g q h) p = L.set (S.place.set g p) q h)
    (ph_part : ∀ g r, S.place.ph (L.setPart g r) = S.place.ph g)
    (set_part : ∀ g p r, S.place.set (L.setPart g r) p = L.setPart (S.place.set g p) r)
    (mph_s : ∀ g q, M.ph (S.place.set g q) = M.ph g)
    (mheld_s : ∀ g q, M.held (S.place.set g q) = M.held g)
    (hsleep : ∀ G rX m t, U₀ G rX m → (C.ph (G t)).waits = true →
      M.ph (G t) = .away ∨ (M.ph (G t) = .holdsAway ∧ M.nest C.Ep.ptr))
    (kstep : ∀ t G G' rX rX' m m' sB rL rH rX₀ rX₀', S.prim.Step t G rX m G' rX' m' →
      rX = rsum sB rX₀ → rX' = rsum sB rX₀' →
      C.StepRest m m' rX₀ rX₀' → Res.Sim sB (FLock.side M m rL rH) →
      M.Keeps G m rL rH rX₀ → M.Keeps G' m' rL rH rX₀' → U₀ G rX₀ m → U₀ G' rX₀' m')
    (holdLive : ∀ G rX m v, L.Inv G rX m → FLock.Pair.U M U₀ G rX m → L.ph (G v) = .holdsAway →
      P.Live v G m)
    (win : C.Win U₀) :
    S.Fits P (FLock.Pair.U M U₀) (fun g => okS g ∧ (M.ph g = .away ∨ M.ph g = .holdsAway)) :=
  have hRM : ∀ G, (M.R G).Unshared := fun G => by rw [W.mR]; exact FAssn.Unshared.emp
  have hrole : ∀ {g g' : γ}, S.ph g' = S.ph g → (C.sx g' ↔ C.sx g) := fun e => by
    rw [S.sx_iff, S.sx_iff, e]
  ⟨W.pair.symm.fits
    (W.pair.inv_swap (fun _ _ _ hf => FLock.NoGatherHeld.of_R hRM hf)
      (fun _ _ _ hf => FLock.NoGatherHeld.of_R (lR_unshared W) hf) inv)
    fin joins
    (fun g p h => by rw [okS_l, W.pair.ph_ba])
    (fun g r => by rw [okS_lpart, ← W.pair.setPart, M.ph_setPart])
    (fun _ _ _ _ _ hok hi _ hs ⟨_, hw, hn⟩ => have := hs.hasWord_queued hw hn
      FLock.Pair.away_of hi (hok.2.imp id fun h => ⟨h, hnM⟩))
    (fun G rL rH rX m m' t p h hok hn _ hi hk hu hs hb htr =>
      stable G rL rH rX m m' t p h hok.1 hok.2 hn hi hk hu hs hb htr)
    atStop step
    (.of_R (lR_unshared W))
    kfin kjoins
    (fun G _ _ _ rX m hsB hk hu =>
      ⟨FPrim.ofWords_sub_rsum (hsub G rX m hu).1 (hsB.disj hk.side_disj), (hsub G rX m hu).2⟩)
    (fun Wd hWd => (c_apart W Wd hWd).1)
    lph lpart lheld lR ph_l set_l ph_part set_part
    (fun _ g q h => hrole (congrArg Prod.snd (ph_l g q h)))
    (fun _ g r => hrole (congrArg Prod.snd (ph_part g r)))
    (fun g p q hp hq => by
      show (okS (S.place.set g p) ∧
          (M.ph (S.place.set g p) = .away ∨ M.ph (S.place.set g p) = .holdsAway)) ↔
        (okS (S.place.set g q) ∧
          (M.ph (S.place.set g q) = .away ∨ M.ph (S.place.set g q) = .holdsAway))
      rw [mph_s, mph_s, okS_calm g p q hp hq])
    (fun t G rX m G' rX' m' hs hU =>
      FLock.Pair.U_semStep W.pair.symm hs hU (fun G rX m hu => (hsub G rX m hu).1) mph_s mheld_s
        lpart (fun g q h => congrArg Prod.fst (ph_l g q h))
        (fun _ _ _ _ h => by rw [W.mR] at h ⊢; exact h)
        (fun _ _ _ _ _ hk _ Wd hWd l hl => Classical.byContradiction fun hn => by
          have hM := FLock.Keeps.side_owned W.mR hk hn
          obtain ⟨h1, h2, h3⟩ := hl
          obtain ⟨h1', h2', h3'⟩ := hM
          rcases (c_apart W Wd hWd).2 with h | h | h
          · exact h (h1'.symm.trans h1)
          · omega
          · omega)
        (ep_key_ne W) hsleep fun sB rL rH rX₀ rX₀' => kstep t G G' rX rX' m m' sB rL rH rX₀ rX₀' hs)
    holdLive,
  fun g hok => okS_s g hok.1,
  fun G _ m ⟨_, _, _, _, _, _, _, hu⟩ => win G _ m hu⟩

/-! ## The protocol from the product -/

/-- The semaphore's places alone, as the rwlock's primitive's place. -/
theorem prim_sp (g : γ) (q : CPh × SPh) : W.prim.pl.set g (W.ph g, q) = S.place.set g q := by
  show W.set (S.place.set g q) (W.ph g) = S.place.set g q
  rw [← W.ph_sp g q, W.set_self]

/-- **The reader/writer protocol from the two-lock product** (module doc; ledger
#two-lock-product, item (5)): the outer mutex's view (`fitsM`) and the semaphore's (`fitsS`), both
at the client's base `U₀`, and the client's obligations at `U₀`. The relabels around the other
lock's code (`mnap`, `munnap`, `maway`, `munaway` at the outer mutex; `laway`, `lunaway` at the
semaphore's mutex) keep the other lock (`FLock.Pair.U_setA`); the writer's take and the last
reader's give at the semaphore (`utake`, `upost`) keep the outer mutex's place and held resource,
and it holds no bytes, so it stays kept (`FLock.Pair.U_relabel`); the client keeps `U₀` over each,
and gives that only the writer at `ww` is at the semaphore's `wt` (`wtw`) and the writer's
liveness (`wlive`). -/
theorem Fits.ofProduct {okS : γ → Prop}
    (hm : M.Fits W.prim P (FLock.Pair.U L U₀)
      (fun g => okM g ∧ L.ph g = .away ∧ W.prim.calm (W.place.ph g)))
    (hs : S.Fits P (FLock.Pair.U M U₀) (fun g => okS g ∧ (M.ph g = .away ∨ M.ph g = .holdsAway)))
    (okM_set : ∀ g a, okM (W.set g a) ↔ okM g) (okS_set : ∀ g a, okS (W.set g a) ↔ okS g)
    (okS_m : ∀ g q h, okS (M.set g q h) ↔ okS g) (okS_part : ∀ g r, okS (M.setPart g r) ↔ okS g)
    (okM_l : ∀ g q h, okM (L.set g q h) ↔ okM g)
    (mnap : ∀ G rX m t g, W.ph g = .ww → L.ph g = .out → M.ph g = .holds →
      U₀ (upd G t g) rX m → U₀ (upd G t (M.set g .holdsAway (M.held g))) rX m)
    (munnap : ∀ G rX m t g, W.ph g = .wr → L.ph g = .out → M.ph g = .holdsAway →
      U₀ (upd G t g) rX m → U₀ (upd G t (M.set g .holds (M.held g))) rX m)
    (laway : ∀ G rX m t g, L.ph g = .out → (M.ph g = .out ∨ M.ph g = .holds) →
      U₀ (upd G t g) rX m → U₀ (upd G t (L.set g .away rnil)) rX m)
    (lunaway : ∀ G rX m t g, L.ph g = .away → (M.ph g = .out ∨ M.ph g = .holds) →
      U₀ (upd G t g) rX m → U₀ (upd G t (L.set g .out rnil)) rX m)
    (maway : ∀ G rX m t g, M.ph g = .out → L.ph g = .out →
      U₀ (upd G t g) rX m → U₀ (upd G t (M.set g .away rnil)) rX m)
    (munaway : ∀ G rX m t g, M.ph g = .away → L.ph g = .out →
      U₀ (upd G t g) rX m → U₀ (upd G t (M.set g .out rnil)) rX m)
    (utake : ∀ G rL rH rX m t g h₁ h₂ r sh sc, W.ph g = .ww → S.cnt (upd G t g) ≠ 0 →
      S.Pool (S.xs (upd G t g)) r → FHeap.Disjoint (L.part g).heap r.heap →
      U₀ (upd G t (S.set (L.set g .holds h₁) (.pst sh sc))) rX m →
      M.Keeps (upd G t (S.set (L.set (L.setPart (W.set g .wr) (rsum (L.part g) r)) .holds h₂)
        (.pst sh sc))) m rL rH rX →
      L.Inv (upd G t (S.set (L.set (L.setPart (W.set g .wr) (rsum (L.part g) r)) .holds h₂)
        (.pst sh sc))) (rsum (FLock.side M m rL rH) rX) m →
      S.Inv (upd G t (S.set (L.set (L.setPart (W.set g .wr) (rsum (L.part g) r)) .holds h₂)
        (.pst sh sc))) m →
      C.Inv L (upd G t (S.set (L.set (L.setPart (W.set g .wr) (rsum (L.part g) r)) .holds h₂)
        (.pst sh sc))) m →
      U₀ (upd G t (S.set (L.set (L.setPart (W.set g .wr) (rsum (L.part g) r)) .holds h₂)
        (.pst sh sc))) rX m)
    (upost : ∀ G rL rH rX m t g r₀ rc h₁ h₂ sh sc, W.ph g = .rp rc →
      U₀ (upd G t (S.set (L.set g .holds h₁) (.pst sh sc))) rX m →
      M.Keeps (upd G t (S.set (L.set (W.set (L.setPart g r₀) .out) .holds h₂) (.pst sh sc))) m
        rL rH rX →
      L.Inv (upd G t (S.set (L.set (W.set (L.setPart g r₀) .out) .holds h₂) (.pst sh sc)))
        (rsum (FLock.side M m rL rH) rX) m →
      S.Inv (upd G t (S.set (L.set (W.set (L.setPart g r₀) .out) .holds h₂) (.pst sh sc))) m →
      C.Inv L (upd G t (S.set (L.set (W.set (L.setPart g r₀) .out) .holds h₂) (.pst sh sc))) m →
      U₀ (upd G t (S.set (L.set (W.set (L.setPart g r₀) .out) .holds h₂) (.pst sh sc))) rX m)
    (wtw : ∀ G rX m u, U₀ G rX m → S.ph (G u) = .wt → W.ph (G u) = .ww)
    (wlive : ∀ t G₁ m₁, W.ph (G₁ t) = .ww → (∃ i jr e, C.ph (G₁ t) = .reg i jr false e) →
      L.ph (G₁ t) = .away → P.inv G₁ m₁ → FCond.sOf (C.lastS m₁) = 0 →
      (∀ v, (C.ph (G₁ v)).sig = false) → S.cnt G₁ = 0 → P.Live t G₁ m₁) :
    W.Fits P (FLock.Pair.U L U₀) (FLock.Pair.U M U₀) okM okS := by
  -- the outer mutex's coordinates through the semaphore's, its mutex's, the part's and the
  -- rwlock's (`hm.lph`/`lheld`, `FLock.Pair`)
  have pS : ∀ g s, M.ph (S.set g s) = M.ph g := fun g s => by
    rw [← S.place_s, ← prim_sp (W := W), hm.lph]
  have hS : ∀ g s, M.held (S.set g s) = M.held g := fun g s => by
    rw [← S.place_s, ← prim_sp (W := W), hm.lheld]
  have pP : ∀ g r, M.ph (L.setPart g r) = M.ph g := fun g r => by
    rw [← W.pair.setPart, M.ph_setPart]
  have hP : ∀ g r, M.held (L.setPart g r) = M.held g := fun g r => by
    rw [← W.pair.setPart, M.held_setPart]
  have pW : ∀ g a, M.ph (W.set g a) = M.ph g := fun g a => by rw [← prim_set, hm.lph]
  have hW : ∀ g a, M.held (W.set g a) = M.held g := fun g a => by rw [← prim_set, hm.lheld]
  -- a relabel of `t` that keeps its place and held resource at the outer mutex keeps it: it
  -- protects nothing, so `t`'s new part is apart from what it holds of it (`Facts.held_heap`)
  have rel : ∀ {G : ThreadId → γ} {rX : Res} {m : Mem} {t : ThreadId} {g g' : γ},
      M.ph g' = M.ph g → M.held g' = M.held g → FLock.Pair.U M U₀ (upd G t g) rX m →
      (∀ sB rL rH rX₀, rX = rsum sB rX₀ → Res.Sim sB (FLock.side M m rL rH) →
        M.Keeps (upd G t g') m rL rH rX₀ → U₀ (upd G t g) rX₀ m → U₀ (upd G t g') rX₀ m) →
      FLock.Pair.U M U₀ (upd G t g') rX m := by
    intro G rX m t g g' hph hheld hU hcl
    refine FLock.Pair.U_relabel hU hph hheld (fun r h => by rw [W.mR] at h ⊢; exact h)
      (fun rL hf => ?_) hcl
    have h := hf.held_heap W.mR t
    rw [upd_self] at h
    rw [h]; exact FHeap.disjoint_empty _
  exact {
    m := hm
    s := hs
    okM_set := okM_set
    okS_set := okS_set
    okS_m := okS_m
    okS_part := okS_part
    okM_l := okM_l
    mnap := fun G rX m t g hw hl hg hU _ =>
      W.pair.U_setA hU fun rX₀ hu => mnap G rX₀ m t g hw hl hg hu
    munnap := fun G rX m t g hw hl hg hU _ =>
      W.pair.U_setA hU fun rX₀ hu => munnap G rX₀ m t g hw hl hg hu
    laway := fun G rX m t g hl hg hU _ =>
      W.pair.symm.U_setA hU fun rX₀ hu => laway G rX₀ m t g hl hg hu
    lunaway := fun G rX m t g hl hg hU _ =>
      W.pair.symm.U_setA hU fun rX₀ hu => lunaway G rX₀ m t g hl hg hu
    maway := fun G rX m t g hg hl hU _ =>
      W.pair.U_setA hU fun rX₀ hu => maway G rX₀ m t g hg hl hu
    munaway := fun G rX m t g hg hl hU _ =>
      W.pair.U_setA hU fun rX₀ hu => munaway G rX₀ m t g hg hl hu
    utake := fun G rX m t g h₁ h₂ r sh sc hw hc hp hd hU hL hS' hC =>
      rel (by simp only [pS, pP, pW, W.pair.ph_ba]) (by simp only [hS, hP, hW, W.pair.held_ba]) hU
        fun sB rL rH rX₀ he hsB hk hu => by
          subst he
          exact utake G rL rH rX₀ m t g h₁ h₂ r sh sc hw hc hp hd hu hk
            (FLock.Pair.inv_side hL hsB) hS' hC
    upost := fun G rX m t g r₀ rc h₁ h₂ sh sc hw hU hL hS' hC =>
      rel (by simp only [pS, pP, pW, W.pair.ph_ba]) (by simp only [hS, hP, hW, W.pair.held_ba]) hU
        fun sB rL rH rX₀ he hsB hk hu => by
          subst he
          exact upost G rL rH rX₀ m t g r₀ rc h₁ h₂ sh sc hw hu hk
            (FLock.Pair.inv_side hL hsB) hS' hC
    wtw := fun G m u hi hst => by
      obtain ⟨_, -, _, _, _, rX₀, -, -, -, hu⟩ := (hm.inv G m).mp hi
      exact wtw G rX₀ m u hu hst
    wlive := wlive }

end FRw

end Zig
