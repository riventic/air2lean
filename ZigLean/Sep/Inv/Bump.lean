import ZigLean.Sep.Alloc.ResetLedger
import ZigLean.Sep.Fsym.AutoRules
import ZigLean.Sep.Fsym.AutoClaims

/-!
# The bump-ledger family (P09, `docs/invariant-synthesis.md` §Layers, 3)

A **bump allocator** hands out grants from the front of one region and moves an index past them.
`bump t N γ e ei` is everything such an allocator owns besides the word that stores the index:
the ledger `γ` at epoch `e` with its receipts (`ZigLean/Sep/Alloc/ResetLedger.lean`), a share of
the region's block, the free tail `[ei, cap)` with its claim, the receipt of the region's claim,
and the junk (padding, and what frees and shrinks of grants that are not the last one gave back).
The region `N` (`BumpBuf`) is any region of any block, and `t` is the tag of the world it came
from (`none`, or a parent allocator's epoch), so nothing here names a module's struct.

`bump` is one atom for `fsym` (`@[fsym_atom]`). The walk of an entry reads it by its facts and
providers (`bump_facts`, `AddrOf.bump`, `Reaches.bump`, `Active.bump`), and each return that moves
the ledger is closed by one of the family's updates, registered once for every module
(`@[fsym_upd]`):

| update | step |
|---|---|
| `bump_alloc` | a grant is carved behind padding, the index moves to its end |
| `bump_free_last` | the last grant goes back, the index moves to its start |
| `bump_free_other` | any grant goes back, its bytes become junk |
| `bump_shrink_last`, `bump_grow_last` | the last grant changes its length, the index moves with it |
| `bump_shrink_other` | any grant gives back its end, which becomes junk |
| `bump_reset` | the whole epoch token: no grant is out, the region is free again, the next epoch starts |
| `bump_start` | a free region with its claim starts a new ledger at epoch `0` |
| `bump_junk` | a client that is done with its allocator keeps the bytes as junk |

`bumpInv hdr fits N γ e` is the allocator invariant of the family: `hdr i` is the module's own
memory when its index word holds `i` (generated from its struct, `air2lean-invgen`), next to
`bump` at that index. `bumpInv.ledger` is its reset ledger.

**Coverage** (`Covered`): every byte of a range of a block is junk or a grant's. It is stated for
any range, so an allocator over several regions states it per region.
-/

namespace Zig

open FAssn

/-! ## Coverage of a byte range -/

/-- Every byte `[lo, hi)` of block `b` is junk or lies in a grant of the map `M`. -/
def Covered (b : BlockId) (lo hi : Nat) (M : GMap) (jh : Heap) : Prop :=
  ∀ x, lo ≤ x → x < hi → jh (b, x) ≠ none ∨ ∃ i, GrantHas b x (M i)

/-- **Coverage after one step**: the entry `i` of the map becomes `v` (a new grant, a re-pointed
one, or none), the junk grows, and the covered range ends at `hi'`. The bytes that entry `i` had
and the bytes past the old end must be junk now or `v`'s. -/
theorem Covered.set {b : BlockId} {lo hi hi' i : Nat} {M : GMap} {jh jh' : Heap} {v : Option GRegion}
    (hc : Covered b lo hi M jh) (hjh : ∀ l, jh l ≠ none → jh' l ≠ none)
    (hold : ∀ x, x < hi' → GrantHas b x (M i) → jh' (b, x) ≠ none ∨ GrantHas b x v)
    (hnew : ∀ x, hi ≤ x → x < hi' → jh' (b, x) ≠ none ∨ GrantHas b x v) :
    Covered b lo hi' (M.set i v) jh' := fun x h1 h2 => by
  have put : jh' (b, x) ≠ none ∨ GrantHas b x v → jh' (b, x) ≠ none ∨ ∃ j, GrantHas b x (M.set i v j) :=
    Or.imp_right fun h => ⟨i, by rw [GMap.set_same]; exact h⟩
  by_cases hx : x < hi
  · rcases hc x h1 hx with hj | ⟨j, hj⟩
    · exact .inl (hjh _ hj)
    · by_cases e : j = i
      · subst e; exact put (hold x h2 hj)
      · exact .inr ⟨j, by rwa [GMap.set_ne _ _ e]⟩
  · exact put (hnew x (by omega) h2)

/-! ## The state -/

/-- The region a bump allocator hands out: its pointer and length, its block's address, and the
size and kind labels of its cells. -/
structure BumpBuf where
  ptr : Ptr
  cap : Nat
  A : Nat
  S : Nat
  K : BlockKind

/-- The offset of the region's end. -/
@[fsym_arith] def BumpBuf.fin (N : BumpBuf) : Nat := N.ptr.off.toNat + N.cap

/-- A grant lies in the region, with its block's address and a kind label of the same normal
form. -/
def BumpBuf.Has (N : BumpBuf) : GRegion → Prop
  | (p, n, _, A, K, _) => p.block = N.ptr.block ∧ A = N.A ∧ K.norm = N.K.norm ∧ N.ptr.off ≤ p.off ∧
      p.off.toNat + n ≤ N.fin

/-- The variables of the state: the free tail's bytes, the kept fraction of the block's extent,
the block, a bound of the used grant ids, the grant map and the junk. -/
structure BumpV where
  tail : Array Byte
  q : Frac
  b : BlockId
  mN : Nat
  M : GMap
  jh : Heap

/-- The facts of the variables when the index is `ei`. -/
structure BumpFacts (N : BumpBuf) (ei : Nat) (v : BumpV) : Prop where
  blk : N.ptr.block = some v.b
  off : 0 ≤ N.ptr.off
  addr : N.A + N.fin < 2 ^ 64
  le : ei ≤ N.cap
  tail : v.tail.size = N.cap - ei
  fresh : ∀ i, v.mN ≤ i → v.M i = none
  grants : ∀ i g, v.M i = some g → N.Has g
  cov : Covered v.b N.ptr.off.toNat (N.ptr.off.toNat + ei) v.M v.jh
  lab : ∀ l c, v.jh l = some c → c.addr = N.A ∧ c.kind.norm = N.K.norm

/-- The resources over the variables, without the ledger. -/
def BumpV.parts (t : STag) (N : BumpBuf) (γ e ei : Nat) (v : BumpV) : FAssn :=
  known v.b N.A ⋆ (pshare N.ptr v.q N.fin t ⋆
    (up (regionIn (N.ptr.add (ei : Int)) N.A N.S N.K 1 v.tail) ⋆
      (pclaim N.ptr (N.ptr.off.toNat + ei) N.fin (some (γ, e)) ⋆
        (pcrcpt N.ptr N.ptr.off.toNat N.fin γ e ⋆ JunkAt v.jh))))

/-- **A bump region at index `ei`** (module doc): the ledger `γ` at epoch `e`, whose parent is the
region's world `t`, and the region's parts. -/
@[fsym_atom] def bump (t : STag) (N : BumpBuf) (γ e ei : Nat) : FAssn :=
  FAssn.ex fun v : BumpV => ⟪BumpFacts N ei v⟫ ⋆
    ((gauthP γ e v.M t ⋆ LedgerRcpts γ e v.M) ⋆ v.parts t N γ e ei)

section Upd

variable {t : STag} {N : BumpBuf} {γ e ei : Nat}

/-- Rearrange a state. -/
private theorem eac {P Q : FAssn} (h : P = Q) : EUpd P Q := EUpd.of_imp fun _ => of_eq h

/-- Open `bump` in an update's precondition. -/
theorem bump_elim {R Q : FAssn} (h : ∀ v, BumpFacts N ei v →
    EUpd (((gauthP γ e v.M t ⋆ LedgerRcpts γ e v.M) ⋆ v.parts t N γ e ei) ⋆ R) Q) :
    EUpd (bump t N γ e ei ⋆ R) Q :=
  EUpd.ex fun v => EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h) (EUpd.lift (h v))

theorem bump_intro {R : FAssn} {v : BumpV} {r : Res} (hv : BumpFacts N ei v)
    (h : (((gauthP γ e v.M t ⋆ LedgerRcpts γ e v.M) ⋆ v.parts t N γ e ei) ⋆ R) r) :
    (bump t N γ e ei ⋆ R) r :=
  sep_mono_left (fun _ x => ⟨v, sep_lift.mpr ⟨hv, x⟩⟩) h

/-- **The facts after one step** of the entry `i` of the grant map. -/
theorem BumpFacts.step {v w : BumpV} {i ej : Nat} {x : Option GRegion} (h : BumpFacts N ei v)
    (hb : w.b = v.b) (hM : w.M = v.M.set i x) (hmN : v.mN ≤ w.mN) (hi : i < w.mN) (hle : ej ≤ N.cap)
    (ht : w.tail.size = N.cap - ej) (hx : ∀ g, x = some g → N.Has g)
    (hjh : ∀ l, v.jh l ≠ none → w.jh l ≠ none)
    (hlab : ∀ l c, w.jh l = some c → v.jh l = some c ∨ (c.addr = N.A ∧ c.kind.norm = N.K.norm))
    (hold : ∀ y, y < N.ptr.off.toNat + ej → GrantHas v.b y (v.M i) →
      w.jh (v.b, y) ≠ none ∨ GrantHas v.b y x)
    (hnew : ∀ y, N.ptr.off.toNat + ei ≤ y → y < N.ptr.off.toNat + ej →
      w.jh (v.b, y) ≠ none ∨ GrantHas v.b y x) : BumpFacts N ej w where
  blk := hb ▸ h.blk
  off := h.off
  addr := h.addr
  le := hle
  tail := ht
  fresh j hj := by rw [hM, GMap.set_ne _ _ (by omega)]; exact h.fresh j (by omega)
  grants j g hj := by
    rw [hM] at hj
    by_cases e : j = i
    · subst e; rw [GMap.set_same] at hj; exact hx g hj
    · rw [GMap.set_ne _ _ e] at hj; exact h.grants j g hj
  cov := by rw [hb, hM]; exact h.cov.set hjh hold hnew
  lab l c hc := (hlab l c hc).elim (h.lab l c) id

/-- An entry of the map has an id below the bound. -/
theorem BumpFacts.lt {v : BumpV} {i : Nat} {g : GRegion} (h : BumpFacts N ei v) (hM : v.M i = some g) :
    i < v.mN := Nat.lt_of_not_le fun hle => by rw [h.fresh i hle] at hM; cases hM

/-- **The grant that a token names lies in the region.** -/
theorem bump_grant {i : Nat} {g : GRegion} : MemFacts (bump t N γ e ei ⋆ gfrag γ e i g) (N.Has g) := by
  intro m r rF hh h hs
  obtain ⟨v, h⟩ := sep_ex.mp h
  obtain ⟨hv, h⟩ := sep_lift.mp (sep_assoc h)
  exact hv.grants i g (ledger_grant_fact (X := LedgerRcpts γ e v.M ⋆ v.parts t N γ e ei) m r rF hh
    (of_eq (by ac_rfl) h) hs)

/-! ## The updates -/

/-- A region with labels of the region's normal form is one with its labels. -/
private theorem relabel {p : Ptr} {a : Nat} {S S' : Nat} {K K' : BlockKind} {bs : Array Byte} {R : FAssn}
    {A : Nat} (hK : K'.norm = K.norm) :
    EUpd (up (regionIn p A S K a bs) ⋆ R) (up (regionIn p A S' K' a bs) ⋆ R) :=
  EUpd.frame (EUpd.relabel hK)

/-- Pointers of one block are equal when their offsets are. -/
private theorem ptr_eq {p q : Ptr} (hb : p.block = q.block) (ho : p.off = q.off) : p = q := by
  cases p; cases q; simp_all

/-- **A grant is carved**: the padding between the index and `p` joins the junk, half of the kept
share is lent at the grant's end against a receipt (`ledger_issue`), and the client's fee is kept
with it. The index moves to the grant's end `ej`. -/
theorem bump_alloc {p : Ptr} {ej a : Nat} {φ : Frac} (hb : p.block = N.ptr.block)
    (hlo : N.ptr.off + ei ≤ p.off) (hhi : p.off.toNat ≤ N.ptr.off.toNat + ej) (hcap : ej ≤ N.cap)
    (hal : (N.A + p.off.toNat) % a = 0) :
    EUpd (bump t N γ e ei ⋆ epFee γ e φ)
      (bump t N γ e ej ⋆ FAssn.ex fun bs : Array Byte => FAssn.ex fun q => FAssn.ex fun i =>
        ⟪bs.size = N.ptr.off.toNat + ej - p.off.toNat⟫ ⋆
        (up (regionIn p N.A N.S N.K a bs) ⋆ (gfrag γ e i (p, bs.size, q, N.A, N.K, φ) ⋆
          (pshare p q (p.off.toNat + bs.size) (some (γ, e)) ⋆
            pclaim p p.off.toNat (p.off.toNat + bs.size) (some (γ, e)))))) := by
  refine bump_elim fun v hv => ?_
  have h0 := hv.off
  have hsz := hv.tail
  -- the tail: the padding (`k` bytes), the grant (`n` bytes), the rest
  obtain ⟨k, hk⟩ : ∃ k, p.off.toNat = N.ptr.off.toNat + ei + k := ⟨p.off.toNat - (N.ptr.off.toNat + ei), by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, N.ptr.off.toNat + ej = p.off.toNat + n := ⟨_, (Nat.add_sub_cancel' hhi).symm⟩
  let rest := v.tail.extract k v.tail.size
  let bs := rest.extract 0 n
  have hrest : rest.size = N.cap - ei - k := by simp only [rest, Array.size_extract]; omega
  have hbs : bs.size = n := by simp only [bs, Array.size_extract]; omega
  have ep : (N.ptr.add (ei : Int)).add (k : Int) = p := ptr_eq hb.symm (by simp only [Ptr.add]; omega)
  have ew : p.add (n : Int) = N.ptr.add (ej : Int) := ptr_eq hb (by simp only [Ptr.add]; omega)
  let F := known v.b N.A ⋆ (pclaim N.ptr (N.ptr.off.toNat + ei) N.fin (some (γ, e)) ⋆
    pcrcpt N.ptr N.ptr.off.toNat N.fin γ e)
  let GR := up (regionIn p N.A N.S N.K a bs)
  let RT := up (regionIn (N.ptr.add (ej : Int)) N.A N.S N.K 1 (rest.extract n rest.size))
  refine EUpd.trans (EUpd.of_imp (P' := FAssn.ex fun jh' =>
      ⟪JunkGrew N.ptr ei (ei + k) v.jh jh' ∧ JunkFrom N.A N.K v.jh jh'⟫ ⋆
        ((gauthP γ e v.M t ⋆ (pshare N.ptr v.q N.fin t ⋆ (LedgerRcpts γ e v.M ⋆ epFee γ e φ))) ⋆
          (JunkAt jh' ⋆ (GR ⋆ (RT ⋆ F))))) fun r h => ?_) (EUpd.exAll fun jh' => EUpd.lift fun ⟨hg, hf⟩ => ?_)
  · have h := of_eq (Q := up (regionIn (N.ptr.add (ei : Int)) N.A N.S N.K 1 v.tail) ⋆ (JunkAt v.jh ⋆
        ((gauthP γ e v.M t ⋆ (pshare N.ptr v.q N.fin t ⋆ (LedgerRcpts γ e v.M ⋆ epFee γ e φ))) ⋆ F)))
      (by simp only [BumpV.parts, F]; ac_rfl) h
    have h := sep_mono_left (Q := up (regionIn (N.ptr.add (ei : Int)) N.A N.S N.K 1 (v.tail.extract 0 k)) ⋆
        (GR ⋆ RT)) (fun _ x => by
      have x := up_regionIn_split (k := k) (a' := a) (by omega) (by
        simp only [Ptr.add]; rw [show N.A + (N.ptr.off + (ei : Int)).toNat + k = N.A + p.off.toNat by omega]
        exact hal) x
      rw [ep] at x
      refine sep_mono_right (fun _ y => ?_) x
      have y := up_regionIn_split (k := n) (a' := 1) (show n ≤ rest.size by omega) (Nat.mod_one _) y
      rw [ew] at y; exact y) h
    obtain ⟨jh', hg, hf, h⟩ := junk_grew (p := N.ptr) (q := N.ptr.add (ei : Int)) (A := N.A) (S := N.S)
      (K := N.K) (a := 1) (bs := v.tail.extract 0 k) (jh := v.jh) (lo := ei) h0 rfl rfl
      (R := GR ⋆ (RT ⋆ ((gauthP γ e v.M t ⋆ (pshare N.ptr v.q N.fin t ⋆ (LedgerRcpts γ e v.M ⋆
        epFee γ e φ))) ⋆ F))) (of_eq (by ac_rfl) h)
    rw [show ei + (v.tail.extract 0 k).size = ei + k by simp only [Array.size_extract]; omega] at hg
    exact ⟨jh', sep_lift.mpr ⟨⟨hg, hf⟩, of_eq (by ac_rfl) h⟩⟩
  refine EUpd.trans (EUpd.frame (ledger_issue (i := v.mN) (A := N.A) (K := N.K) (n := n) (p := p)
    (hv.fresh _ (Nat.le_refl _)) hv.blk (hb.trans hv.blk) (by unfold BumpBuf.fin; omega))) ?_
  -- the padding's claim is forgotten, the grant's is carved
  let g : GRegion := (p, n, v.q.half, N.A, N.K, φ)
  let w : BumpV := ⟨rest.extract n rest.size, v.q.half, v.b, v.mN + 1, v.M.set v.mN (some g), jh'⟩
  have hcl : pclaim N.ptr (N.ptr.off.toNat + ei) N.fin (some (γ, e)) =
      (pclaim N.ptr (N.ptr.off.toNat + ei) p.off.toNat (some (γ, e)) ⋆
        (pclaim p p.off.toNat (p.off.toNat + n) (some (γ, e)) ⋆
          pclaim N.ptr (N.ptr.off.toNat + ej) N.fin (some (γ, e)))) := by
    rw [pclaim_rebase hb, ← hn, pclaim_split (by omega) (by unfold BumpBuf.fin; omega),
      pclaim_split (by omega) (by unfold BumpBuf.fin; omega)]
  refine EUpd.trans (eac (Q := pclaim N.ptr (N.ptr.off.toNat + ei) p.off.toNat (some (γ, e)) ⋆
    ((((gauthP γ e w.M t ⋆ LedgerRcpts γ e w.M) ⋆ w.parts t N γ e ej)) ⋆
      (GR ⋆ (gfrag γ e v.mN g ⋆ (pshare p v.q.half (p.off.toNat + n) (some (γ, e)) ⋆
        pclaim p p.off.toNat (p.off.toNat + n) (some (γ, e)))))))
    (by simp only [F, hcl, BumpV.parts, w, RT, g]; ac_rfl)) (EUpd.trans pclaim_drop ?_)
  have hw : BumpFacts N ej w := hv.step (i := v.mN) (x := some g) rfl rfl (Nat.le_succ _) (Nat.lt_succ_self _)
    hcap (by simp only [w, Array.size_extract]; omega)
    (fun _ h => by cases h; exact ⟨hb, rfl, rfl, by omega, by unfold BumpBuf.fin; omega⟩) hg.1
    (fun l c h => (hf l c h).imp_right fun h => ⟨h.1, by rw [h.2]⟩)
    (fun y _ h => by rw [hv.fresh _ (Nat.le_refl _)] at h; exact h.elim)
    (fun y h1 h2 => if h : y < p.off.toNat then .inl (hg.2 _ _ hv.blk h1 (by omega))
      else .inr ⟨hb.trans hv.blk, by omega, by omega⟩)
  exact EUpd.of_imp fun _ h => bump_intro hw (sep_mono_right (fun _ x =>
    ⟨bs, v.q.half, v.mN, sep_lift.mpr ⟨by omega, by rw [hbs]; exact x⟩⟩) h)

/-- The ghost part of a `free`: the grant's share goes back against its receipt and joins the kept
one, the grant is retired, its fee comes back. -/
private theorem ledger_back {i n A : Nat} {M : GMap} {p : Ptr} {q qh φ : Frac} {K : BlockKind}
    (hb : p.block = N.ptr.block) :
    EUpd (gauthP γ e M t ⋆ (gfrag γ e i (p, n, q, A, K, φ) ⋆ (pshare p q (p.off.toNat + n) (some (γ, e)) ⋆
        (LedgerRcpts γ e M ⋆ pshare N.ptr qh N.fin t))))
      ((gauthP γ e (M.set i none) t ⋆ LedgerRcpts γ e (M.set i none)) ⋆ (pshare N.ptr (qh.add q) N.fin t ⋆
        epFee γ e φ)) := by
  refine EUpd.trans (eac (Q := (gauthP γ e M t ⋆ (gfrag γ e i (p, n, q, A, K, φ) ⋆
    (pshare p q (p.off.toNat + n) (some (γ, e)) ⋆ LedgerRcpts γ e M))) ⋆ pshare N.ptr qh N.fin t)
    (by ac_rfl)) (EUpd.trans (EUpd.frame ledger_return) ?_)
  refine EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h) (EUpd.ex fun b => EUpd.ex fun k => ?_)
  refine EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h) (EUpd.lift fun hpb => ?_)
  have hNb := hb ▸ hpb
  refine EUpd.trans (EUpd.of_imp (P' := (bshare b qh N.fin t ⋆ bshare b q k t) ⋆
      ((gauthP γ e (M.set i none) t ⋆ LedgerRcpts γ e (M.set i none)) ⋆ epFee γ e φ)) fun _ h => ?_) ?_
  · exact sep_assoc' (sep_mono_left (fun _ x => (pshare_iff hNb).mp x) (of_eq (Q := pshare N.ptr qh N.fin t ⋆
      (bshare b q k t ⋆ ((gauthP γ e (M.set i none) t ⋆ LedgerRcpts γ e (M.set i none)) ⋆ epFee γ e φ)))
      (by ac_rfl) h))
  refine EUpd.trans (EUpd.frame (EUpd.trans EUpd.join (EUpd.weaken (Nat.le_max_left _ _)))) ?_
  exact EUpd.of_imp fun _ h => of_eq (by ac_rfl)
    (sep_mono_left (Q := pshare N.ptr (qh.add q) N.fin t) (fun _ x => (pshare_iff hNb).mpr x) h)

/-- Open `bump` next to a grant's token: the grant is in the map. -/
theorem bump_elim_grant {i : Nat} {g : GRegion} {R Q : FAssn} (h : ∀ v, BumpFacts N ei v → v.M i = some g →
    EUpd (gauthP γ e v.M t ⋆ (gfrag γ e i g ⋆ (LedgerRcpts γ e v.M ⋆ (v.parts t N γ e ei ⋆ R)))) Q) :
    EUpd (bump t N γ e ei ⋆ (gfrag γ e i g ⋆ R)) Q :=
  bump_elim fun v hv => EUpd.trans (eac (by ac_rfl)) (EUpd.withFact ledger_grant_fact (h v hv))

/-- Open the bytes of a given size that an update takes. (The size is a fact of the update's
precondition, so the planner carves them out of a larger region that the state holds.) -/
private theorem sized_elim {F : Array Byte → FAssn} {c : Nat} {X Y Z Q : FAssn}
    (h : ∀ bs, bs.size = c → EUpd (X ⋆ (Y ⋆ (F bs ⋆ Z))) Q) :
    EUpd (X ⋆ (Y ⋆ ((FAssn.ex fun bs : Array Byte => ⟪bs.size = c⟫ ⋆ F bs) ⋆ Z))) Q :=
  EUpd.trans (eac (Q := (FAssn.ex fun bs : Array Byte => ⟪bs.size = c⟫ ⋆ F bs) ⋆ (X ⋆ (Y ⋆ Z))) (by ac_rfl))
    (EUpd.ex fun bs => EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h)
      (EUpd.lift fun hs => EUpd.trans (eac (by ac_rfl)) (h bs hs)))

/-- Bytes at the end of the used part, with their claim, join the tail. -/
private theorem tail_back {ej a S lo hi : Nat} {K : BlockKind} {p p' : Ptr} {tl tail : Array Byte} {c : STag}
    (hp : p.block = N.ptr.block) (hb : p'.block = N.ptr.block)
    (ho : p'.off = N.ptr.off + ej) (hlo : lo = N.ptr.off.toNat + ej) (hhi : hi = N.ptr.off.toNat + ei)
    (hs : ej + tl.size = ei) (hle : ei ≤ N.cap) (hK : K.norm = N.K.norm) :
    EUpd (up (regionIn p' N.A S K a tl) ⋆ (up (regionIn (N.ptr.add (ei : Int)) N.A N.S N.K 1 tail) ⋆
        (pclaim p lo hi c ⋆ pclaim N.ptr (N.ptr.off.toNat + ei) N.fin c)))
      (up (regionIn (N.ptr.add (ej : Int)) N.A N.S N.K 1 (tl ++ tail)) ⋆
        pclaim N.ptr (N.ptr.off.toNat + ej) N.fin c) := by
  subst hlo hhi
  obtain rfl : p' = N.ptr.add (ej : Int) := ptr_eq hb ho
  rw [pclaim_rebase hp, pclaim_split (by omega) (by unfold BumpBuf.fin; omega)]
  have ew : N.ptr.add (ei : Int) = (N.ptr.add (ej : Int)).add (tl.size : Int) :=
    ptr_eq rfl (by simp only [Ptr.add]; omega)
  refine EUpd.trans (relabel (S' := N.S) (K' := N.K) hK.symm) (EUpd.of_imp fun _ h => ?_)
  exact sep_mono_left (fun _ x => up_imp (fun _ y => ⟨Nat.mod_one _, y.2⟩) (up_regionIn_join ew x))
    (sep_assoc' h)

/-- Bytes of a grant join the junk. -/
private theorem junk_give {A S a lo : Nat} {K : BlockKind} {p p' : Ptr} {tl : Array Byte} {jh : Heap} {R : FAssn}
    (hp0 : 0 ≤ p.off) (hb : p'.block = p.block) (ho : p'.off = p.off + lo) :
    EUpd ((up (regionIn p' A S K a tl) ⋆ JunkAt jh) ⋆ R)
      (FAssn.ex fun jh' => ⟪JunkGrew p lo (lo + tl.size) jh jh' ∧ JunkFrom A K jh jh'⟫ ⋆ (JunkAt jh' ⋆ R)) :=
  EUpd.of_imp fun _ h =>
    let ⟨jh', hg, hf, h⟩ := junk_grew hp0 hb ho h
    ⟨jh', sep_lift.mpr ⟨⟨hg, hf⟩, h⟩⟩

/-- **The last grant goes back**: its bytes and claim join the tail, the index moves back to its
start `ej`. -/
theorem bump_free_last {i A S a ej : Nat} {p : Ptr} {q φ : Frac} {K : BlockKind} {bs : Array Byte}
    (hlast : p.off.toNat + bs.size = N.ptr.off.toNat + ei) (hej : N.ptr.off.toNat + ej = p.off.toNat) :
    EUpd (bump t N γ e ei ⋆ (gfrag γ e i (p, bs.size, q, A, K, φ) ⋆ (up (regionIn p A S K a bs) ⋆
        (pshare p q (p.off.toNat + bs.size) (some (γ, e)) ⋆
          pclaim p p.off.toNat (p.off.toNat + bs.size) (some (γ, e))))))
      (bump t N γ e ej ⋆ epFee γ e φ) := by
  refine bump_elim_grant fun v hv hM => ?_
  obtain ⟨hb, rfl, hK, hlo, _⟩ := hv.grants _ _ hM
  have h0 := hv.off
  have hle := hv.le
  let F := known v.b N.A ⋆ (pcrcpt N.ptr N.ptr.off.toNat N.fin γ e ⋆ JunkAt v.jh)
  refine EUpd.trans (eac (Q := (gauthP γ e v.M t ⋆ (gfrag γ e i (p, bs.size, q, N.A, K, φ) ⋆
      (pshare p q (p.off.toNat + bs.size) (some (γ, e)) ⋆ (LedgerRcpts γ e v.M ⋆ pshare N.ptr v.q N.fin t)))) ⋆
      ((up (regionIn p N.A S K a bs) ⋆ (up (regionIn (N.ptr.add (ei : Int)) N.A N.S N.K 1 v.tail) ⋆
        (pclaim p p.off.toNat (p.off.toNat + bs.size) (some (γ, e)) ⋆
          pclaim N.ptr (N.ptr.off.toNat + ei) N.fin (some (γ, e))))) ⋆ F))
    (by simp only [BumpV.parts, F]; ac_rfl)) ?_
  refine EUpd.trans (EUpd.frame (ledger_back hb)) (EUpd.trans (EUpd.frameL (EUpd.frame
    (tail_back (ej := ej) hb hb (by omega) (by omega) hlast (by omega) hle hK))) (EUpd.of_imp fun _ h => ?_))
  let w : BumpV := ⟨bs ++ v.tail, v.q.add q, v.b, v.mN, v.M.set i none, v.jh⟩
  have hw : BumpFacts N ej w := hv.step (i := i) (x := none) rfl rfl (Nat.le_refl _) (hv.lt hM)
    (by omega) (by simp only [w, Array.size_append, hv.tail]; omega) (fun _ h => by cases h) (fun _ h => h)
    (fun _ _ h => .inl h) (fun y h1 h2 => by rw [hM] at h2; exact absurd h2.2.1 (by omega))
    (fun y h1 h2 => absurd h2 (by omega))
  exact bump_intro hw (of_eq (by simp only [BumpV.parts, F, w]; ac_rfl) h)

/-- **Any grant goes back**: its bytes join the junk. (Its claim is not needed: `fsym` forgets
it.) -/
theorem bump_free_other {i A S a : Nat} {p : Ptr} {q φ : Frac} {K : BlockKind} {bs : Array Byte} :
    EUpd (bump t N γ e ei ⋆ (gfrag γ e i (p, bs.size, q, A, K, φ) ⋆ (up (regionIn p A S K a bs) ⋆
        pshare p q (p.off.toNat + bs.size) (some (γ, e)))))
      (bump t N γ e ei ⋆ epFee γ e φ) := by
  refine bump_elim_grant fun v hv hM => ?_
  obtain ⟨hb, rfl, hK, hlo, _⟩ := hv.grants _ _ hM
  have h0 := hv.off
  let F := known v.b N.A ⋆ (up (regionIn (N.ptr.add (ei : Int)) N.A N.S N.K 1 v.tail) ⋆
    (pclaim N.ptr (N.ptr.off.toNat + ei) N.fin (some (γ, e)) ⋆ pcrcpt N.ptr N.ptr.off.toNat N.fin γ e))
  refine EUpd.trans (eac (Q := (up (regionIn p N.A S K a bs) ⋆ JunkAt v.jh) ⋆ ((gauthP γ e v.M t ⋆
      (gfrag γ e i (p, bs.size, q, N.A, K, φ) ⋆ (pshare p q (p.off.toNat + bs.size) (some (γ, e)) ⋆
        (LedgerRcpts γ e v.M ⋆ pshare N.ptr v.q N.fin t)))) ⋆ F))
    (by simp only [BumpV.parts, F]; ac_rfl)) ?_
  refine EUpd.trans (junk_give (p := p) (lo := 0) (by omega) rfl (by omega))
    (EUpd.exAll fun jh' => EUpd.lift fun ⟨hg, hf⟩ => ?_)
  let w : BumpV := ⟨v.tail, v.q.add q, v.b, v.mN, v.M.set i none, jh'⟩
  have hw : BumpFacts N ei w := hv.step (i := i) (x := none) rfl rfl (Nat.le_refl _) (hv.lt hM) hv.le hv.tail
    (fun _ h => by cases h) hg.1 (fun l c h => (hf l c h).imp_right fun h => ⟨h.1, by rw [h.2, hK]⟩)
    (fun y _ h => by
      rw [hM] at h; obtain ⟨h1, h2, h3⟩ := h; exact .inl (hg.2 _ _ h1 (by omega) (by omega)))
    (fun y h1 h2 => absurd h2 (by omega))
  exact EUpd.trans (EUpd.frameL (EUpd.frame (ledger_back hb))) (EUpd.of_imp fun _ h =>
    bump_intro hw (of_eq (by simp only [BumpV.parts, F, w]; ac_rfl) h))

/-- **The last grant shrinks** to `n` bytes: the released bytes and their claim join the tail, the
index moves back to the grant's new end `ej`. `q'` is the client's part of the grant's share. -/
theorem bump_shrink_last {i A S n len ej : Nat} {p : Ptr} {q q' φ : Frac} {K : BlockKind}
    (hlast : p.off.toNat + len = N.ptr.off.toNat + ei) (hej : N.ptr.off.toNat + ej = p.off.toNat + n)
    (hn : n ≤ len) :
    EUpd (bump t N γ e ei ⋆ (gfrag γ e i (p, len, q, A, K, φ) ⋆ ((FAssn.ex fun tl : Array Byte =>
        ⟪tl.size = len - n⟫ ⋆ up (regionIn (p.add (n : Int)) A S K 1 tl)) ⋆
          (pshare p q' (p.off.toNat + len) (some (γ, e)) ⋆
            pclaim p (p.off.toNat + n) (p.off.toNat + len) (some (γ, e))))))
      (bump t N γ e ej ⋆ (gfrag γ e i (p, n, q, A, K, φ) ⋆ pshare p q' (p.off.toNat + n) (some (γ, e)))) := by
  refine sized_elim fun tl htl => ?_
  refine bump_elim_grant fun v hv hM => ?_
  obtain ⟨hb, rfl, hK, hlo, _⟩ := hv.grants _ _ hM
  have h0 := hv.off
  have hle := hv.le
  let F := known v.b N.A ⋆ (pshare N.ptr v.q N.fin t ⋆ (pcrcpt N.ptr N.ptr.off.toNat N.fin γ e ⋆ JunkAt v.jh))
  refine EUpd.trans (eac (Q := (gauthP γ e v.M t ⋆ (gfrag γ e i (p, len, q, N.A, K, φ) ⋆
      (pshare p q' (p.off.toNat + len) (some (γ, e)) ⋆ LedgerRcpts γ e v.M))) ⋆
      ((up (regionIn (p.add (n : Int)) N.A S K 1 tl) ⋆ (up (regionIn (N.ptr.add (ei : Int)) N.A N.S N.K 1 v.tail) ⋆
        (pclaim p (p.off.toNat + n) (p.off.toNat + len) (some (γ, e)) ⋆
          pclaim N.ptr (N.ptr.off.toNat + ei) N.fin (some (γ, e))))) ⋆ F))
    (by simp only [BumpV.parts, F]; ac_rfl)) ?_
  refine EUpd.trans (EUpd.frame (ledger_shrink (n' := n) (by omega))) (EUpd.trans (EUpd.frameL (EUpd.frame
    (tail_back (ej := ej) hb hb (by simp only [Ptr.add]; omega) hej.symm hlast (by omega) hle hK)))
    (EUpd.of_imp fun _ h => ?_))
  let g : GRegion := (p, n, q, N.A, K, φ)
  let w : BumpV := ⟨tl ++ v.tail, v.q, v.b, v.mN, v.M.set i (some g), v.jh⟩
  have hw : BumpFacts N ej w := hv.step (i := i) (x := some g) rfl rfl (Nat.le_refl _) (hv.lt hM)
    (by omega) (by simp only [w, Array.size_append, hv.tail]; omega)
    (fun _ h => by cases h; exact ⟨hb, rfl, hK, hlo, by unfold BumpBuf.fin; omega⟩) (fun _ h => h)
    (fun _ _ h => .inl h) (fun y h1 h2 => by rw [hM] at h2; exact .inr ⟨h2.1, h2.2.1, by omega⟩)
    (fun y h1 h2 => absurd h2 (by omega))
  exact bump_intro hw (of_eq (by simp only [BumpV.parts, F, w, g]; ac_rfl) h)

/-- **Any grant shrinks** to `n` bytes: the released bytes join the junk. (Their claim is not
needed: `fsym` forgets it.) -/
theorem bump_shrink_other {i A S n len : Nat} {p : Ptr} {q q' φ : Frac} {K : BlockKind} (hn : n ≤ len) :
    EUpd (bump t N γ e ei ⋆ (gfrag γ e i (p, len, q, A, K, φ) ⋆ ((FAssn.ex fun tl : Array Byte =>
        ⟪tl.size = len - n⟫ ⋆ up (regionIn (p.add (n : Int)) A S K 1 tl)) ⋆
          pshare p q' (p.off.toNat + len) (some (γ, e)))))
      (bump t N γ e ei ⋆ (gfrag γ e i (p, n, q, A, K, φ) ⋆ pshare p q' (p.off.toNat + n) (some (γ, e)))) := by
  refine sized_elim fun tl htl => ?_
  refine bump_elim_grant fun v hv hM => ?_
  obtain ⟨hb, rfl, hK, hlo, hhi⟩ := hv.grants _ _ hM
  have h0 := hv.off
  let F := known v.b N.A ⋆ (pshare N.ptr v.q N.fin t ⋆ (up (regionIn (N.ptr.add (ei : Int)) N.A N.S N.K 1 v.tail) ⋆
    (pclaim N.ptr (N.ptr.off.toNat + ei) N.fin (some (γ, e)) ⋆ pcrcpt N.ptr N.ptr.off.toNat N.fin γ e)))
  refine EUpd.trans (eac (Q := (up (regionIn (p.add (n : Int)) N.A S K 1 tl) ⋆ JunkAt v.jh) ⋆ ((gauthP γ e v.M t ⋆
      (gfrag γ e i (p, len, q, N.A, K, φ) ⋆ (pshare p q' (p.off.toNat + len) (some (γ, e)) ⋆
        LedgerRcpts γ e v.M))) ⋆ F))
    (by simp only [BumpV.parts, F]; ac_rfl)) ?_
  refine EUpd.trans (junk_give (p := p) (lo := n) (by omega) rfl rfl)
    (EUpd.exAll fun jh' => EUpd.lift fun ⟨hg, hf⟩ => ?_)
  let g : GRegion := (p, n, q, N.A, K, φ)
  let w : BumpV := ⟨v.tail, v.q, v.b, v.mN, v.M.set i (some g), jh'⟩
  have hw : BumpFacts N ei w := hv.step (i := i) (x := some g) rfl rfl (Nat.le_refl _) (hv.lt hM) hv.le hv.tail
    (fun _ h => by cases h; exact ⟨hb, rfl, hK, hlo, by omega⟩) hg.1
    (fun l c h => (hf l c h).imp_right fun h => ⟨h.1, by rw [h.2, hK]⟩)
    (fun y _ h => by
      rw [hM] at h; obtain ⟨h1, h2, h3⟩ := h
      exact if hy : y < p.off.toNat + n then .inr ⟨h1, h2, hy⟩ else .inl (hg.2 _ _ h1 (by omega) (by omega)))
    (fun y h1 h2 => absurd h2 (by omega))
  exact EUpd.trans (EUpd.frameL (EUpd.frame (ledger_shrink (n' := n) (by omega)))) (EUpd.of_imp fun _ h =>
    bump_intro hw (of_eq (by simp only [BumpV.parts, F, w, g]; ac_rfl) h))

/-- **The last grant grows** to `n` bytes: the first bytes of the tail and their claim are the
client's, its part `q'` of the grant's share is lent again at the new end (`ledger_regrow`), the
index moves to the grant's new end `ej`. -/
theorem bump_grow_last {i A n len ej : Nat} {p : Ptr} {q q' φ : Frac} {K : BlockKind}
    (hlast : p.off.toNat + len = N.ptr.off.toNat + ei) (hej : N.ptr.off.toNat + ej = p.off.toNat + n)
    (hn : len ≤ n) (hcap : ej ≤ N.cap) (hq : q'.val ≤ q.val) :
    EUpd (bump t N γ e ei ⋆ (gfrag γ e i (p, len, q, A, K, φ) ⋆ pshare p q' (p.off.toNat + len) (some (γ, e))))
      (bump t N γ e ej ⋆ (gfrag γ e i (p, n, q, A, K, φ) ⋆ (pshare p q' (p.off.toNat + n) (some (γ, e)) ⋆
        FAssn.ex fun tl : Array Byte => ⟪tl.size = n - len⟫ ⋆ (up (regionIn (p.add (len : Int)) A N.S K 1 tl) ⋆
          pclaim p (p.off.toNat + len) (p.off.toNat + n) (some (γ, e)))))) := by
  refine bump_elim_grant fun v hv hM => ?_
  obtain ⟨hb, rfl, hK, hlo, _⟩ := hv.grants _ _ hM
  have h0 := hv.off
  have hsz := hv.tail
  let tl := v.tail.extract 0 (n - len)
  let rest := v.tail.extract (n - len) v.tail.size
  have ep : N.ptr.add (ei : Int) = p.add (len : Int) := ptr_eq hb.symm (by simp only [Ptr.add]; omega)
  have ew : (p.add (len : Int)).add ((n - len : Nat) : Int) = N.ptr.add (ej : Int) :=
    ptr_eq hb (by simp only [Ptr.add]; omega)
  let F := known v.b N.A ⋆ (pclaim N.ptr (N.ptr.off.toNat + ei) N.fin (some (γ, e)) ⋆
    (pcrcpt N.ptr N.ptr.off.toNat N.fin γ e ⋆ JunkAt v.jh))
  refine EUpd.trans (EUpd.of_imp (P' := (gauthP γ e v.M t ⋆ (gfrag γ e i (p, len, q, N.A, K, φ) ⋆
      (pshare p q' (p.off.toNat + len) (some (γ, e)) ⋆ (LedgerRcpts γ e v.M ⋆ pshare N.ptr v.q N.fin t)))) ⋆
      (up (regionIn (p.add (len : Int)) N.A N.S N.K 1 tl) ⋆
        (up (regionIn (N.ptr.add (ej : Int)) N.A N.S N.K 1 rest) ⋆ F))) fun _ h => ?_) ?_
  · have h := sep_mono_left (Q := up (regionIn (N.ptr.add (ei : Int)) N.A N.S N.K 1 tl) ⋆
        up (regionIn ((N.ptr.add (ei : Int)).add ((n - len : Nat) : Int)) N.A N.S N.K 1 rest))
      (fun _ x => up_regionIn_split (k := n - len) (a' := 1) (by omega) (Nat.mod_one _) x)
      (of_eq (Q := up (regionIn (N.ptr.add (ei : Int)) N.A N.S N.K 1 v.tail) ⋆ ((gauthP γ e v.M t ⋆
        (gfrag γ e i (p, len, q, N.A, K, φ) ⋆ (pshare p q' (p.off.toNat + len) (some (γ, e)) ⋆
          (LedgerRcpts γ e v.M ⋆ pshare N.ptr v.q N.fin t)))) ⋆ F)) (by simp only [BumpV.parts, F]; ac_rfl) h)
    rw [ep, ew] at h
    exact of_eq (by ac_rfl) h
  refine EUpd.trans (EUpd.frame (ledger_regrow (K' := K) (n' := n) hq hb (by unfold BumpBuf.fin; omega)))
    (EUpd.trans (EUpd.frameL (relabel (S' := N.S) (K' := K) hK)) (EUpd.of_imp fun _ h => ?_))
  let g : GRegion := (p, n, q, N.A, K, φ)
  let w : BumpV := ⟨rest, v.q, v.b, v.mN, v.M.set i (some g), v.jh⟩
  have hw : BumpFacts N ej w := hv.step (i := i) (x := some g) rfl rfl (Nat.le_refl _) (hv.lt hM)
    hcap (by simp only [w, rest, Array.size_extract]; omega)
    (fun _ h => by cases h; exact ⟨hb, rfl, hK, hlo, by unfold BumpBuf.fin; omega⟩) (fun _ h => h)
    (fun _ _ h => .inl h) (fun y h1 h2 => by rw [hM] at h2; exact .inr ⟨h2.1, h2.2.1, by omega⟩)
    (fun y h1 h2 => .inr ⟨hb.trans hv.blk, by omega, by omega⟩)
  have hcl : pclaim N.ptr (N.ptr.off.toNat + ei) N.fin (some (γ, e)) =
      (pclaim p (p.off.toNat + len) (p.off.toNat + n) (some (γ, e)) ⋆
        pclaim N.ptr (N.ptr.off.toNat + ej) N.fin (some (γ, e))) := by
    rw [pclaim_rebase hb, ← hlast, ← hej, pclaim_split (by omega) (by unfold BumpBuf.fin; omega)]
  refine bump_intro hw (of_eq (Q := ((gauthP γ e w.M t ⋆ LedgerRcpts γ e w.M) ⋆ w.parts t N γ e ej) ⋆
    (gfrag γ e i g ⋆ (pshare p q' (p.off.toNat + n) (some (γ, e)) ⋆ FAssn.ex fun tl : Array Byte =>
      ⟪tl.size = n - len⟫ ⋆ (up (regionIn (p.add (len : Int)) N.A N.S K 1 tl) ⋆
        pclaim p (p.off.toNat + len) (p.off.toNat + n) (some (γ, e)))))) rfl ?_)
  have h := of_eq (Q := (up (regionIn (p.add (len : Int)) N.A N.S K 1 tl) ⋆
      pclaim p (p.off.toNat + len) (p.off.toNat + n) (some (γ, e))) ⋆
    (((gauthP γ e w.M t ⋆ LedgerRcpts γ e w.M) ⋆ w.parts t N γ e ej) ⋆
      (gfrag γ e i g ⋆ pshare p q' (p.off.toNat + n) (some (γ, e)))))
    (by simp only [BumpV.parts, F, hcl, w, g]; ac_rfl) h
  exact of_eq (by ac_rfl) (sep_mono_left (Q := FAssn.ex fun tl : Array Byte => ⟪tl.size = n - len⟫ ⋆
    (up (regionIn (p.add (len : Int)) N.A N.S K 1 tl) ⋆ pclaim p (p.off.toNat + len) (p.off.toNat + n) (some (γ, e))))
    (fun _ x => ⟨tl, sep_lift.mpr ⟨by simp only [tl, Array.size_extract]; omega, x⟩⟩) h)

/-- **Reset**: the whole epoch token shows that no grant is out (`ledgerRcpts_epTok_empty`), so
every used byte is junk (`Covered`). The ledger moves to the next epoch (`ledger_bump`), the
region's claim comes back from the past one (`EUpd.prevokeC`) and is lent again (`EUpd.plendC`),
and the used part is a region again (`EUpd.junkRegionLab`) and joins the tail. -/
theorem bump_reset :
    EUpd (bump t N γ e ei ⋆ epTok γ e Frac.one) (bump t N γ (e + 1) 0 ⋆ epTok γ (e + 1) Frac.one) := by
  refine bump_elim fun v hv => ?_
  let T := up (regionIn (N.ptr.add (ei : Int)) N.A N.S N.K 1 v.tail)
  let G := known v.b N.A ⋆ pshare N.ptr v.q N.fin t
  refine EUpd.withFact (φ := N.K ≠ .constGlobal) (fun m r rF hh h hs => ?_) fun hK => ?_
  · obtain ⟨_, _, _, _, hft, _⟩ := of_eq (Q := T ⋆ (((gauthP γ e v.M t ⋆ LedgerRcpts γ e v.M) ⋆ epTok γ e Frac.one) ⋆
      (G ⋆ (pclaim N.ptr (N.ptr.off.toNat + ei) N.fin (some (γ, e)) ⋆ (pcrcpt N.ptr N.ptr.off.toNat N.fin γ e ⋆
        JunkAt v.jh))))) (by simp only [BumpV.parts, T, G]; ac_rfl) h
    exact hft.1.2.1
  refine EUpd.trans (eac (Q := ((gauthP γ e v.M t ⋆ LedgerRcpts γ e v.M) ⋆ epTok γ e Frac.one) ⋆ (T ⋆ (G ⋆
      (pclaim N.ptr (N.ptr.off.toNat + ei) N.fin (some (γ, e)) ⋆ (pcrcpt N.ptr N.ptr.off.toNat N.fin γ e ⋆
        JunkAt v.jh))))) (by simp only [BumpV.parts, T, G]; ac_rfl)) ?_
  refine EUpd.withFact (φ := v.M = GMap.empty) (fun m r rF hh hp hs =>
    ledgerRcpts_epTok_empty m r rF hh hp hs) fun hM => ?_
  rw [hM]
  refine EUpd.trans (EUpd.frame ledger_bump) ?_
  -- the region's claim, back and lent again; the old tail claim is dropped
  let H := LedgerRcpts γ (e + 1) GMap.empty ⋆ (epTok γ (e + 1) Frac.one ⋆ (T ⋆ G))
  refine EUpd.trans (eac (Q := pclaim N.ptr (N.ptr.off.toNat + ei) N.fin (some (γ, e)) ⋆
    ((gauthP γ (e + 1) GMap.empty t ⋆ pcrcpt N.ptr N.ptr.off.toNat N.fin γ e) ⋆ (JunkAt v.jh ⋆ H)))
    (by simp only [H]; ac_rfl)) (EUpd.trans pclaim_drop ?_)
  refine EUpd.trans (EUpd.frame (EUpd.trans (EUpd.prevokeC (Nat.lt_succ_self e)) EUpd.plendC)) ?_
  -- the used part is a region again
  refine EUpd.trans (EUpd.frameL (EUpd.frame (EUpd.junkRegionLab (p := N.ptr) (n := ei) (A := N.A) (S := N.S)
    (K := N.K) hv.blk hv.off hK (fun x c _ _ hx => hv.lab _ c hx) fun x h1 h2 => ?_))) ?_
  · rcases hv.cov x h1 h2 with h | ⟨i, h⟩
    · exact h
    · rw [hM] at h; exact h.elim
  let jh := v.jh.cut v.b N.ptr.off.toNat (N.ptr.off.toNat + ei)
  let L := gauthP γ (e + 1) GMap.empty t ⋆ (pclaim N.ptr N.ptr.off.toNat N.fin (some (γ, e + 1)) ⋆
    pcrcpt N.ptr N.ptr.off.toNat N.fin γ (e + 1))
  refine EUpd.trans (eac (Q := (FAssn.ex fun bs : Array Byte => ⟪bs.size = ei⟫ ⋆
    up (regionIn N.ptr N.A N.S N.K 1 bs)) ⋆ (JunkAt jh ⋆ (L ⋆ H))) (by simp only [L, jh]; ac_rfl))
    (EUpd.ex fun bs => EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h) (EUpd.lift fun hbs => EUpd.of_imp fun _ h => ?_))
  have hsz := hv.tail
  have hle := hv.le
  let w : BumpV := ⟨bs ++ v.tail, v.q, v.b, 0, GMap.empty, jh⟩
  have hw : BumpFacts N 0 w :=
    ⟨hv.blk, hv.off, hv.addr, Nat.zero_le _, by simp only [w, Array.size_append]; omega, fun _ _ => rfl,
      fun _ _ h => (by cases h), fun x h1 h2 => absurd h2 (by omega), fun l c h => hv.lab l c (by
        simp only [w, jh, Heap.cut] at h; split at h; cases h; exact h)⟩
  have e0 : N.ptr.add ((0 : Nat) : Int) = N.ptr := by simp [Ptr.add]
  have h := sep_mono_left (Q := up (regionIn (N.ptr.add ((0 : Nat) : Int)) N.A N.S N.K 1 (bs ++ v.tail)))
    (fun _ x => by rw [e0]; exact up_regionIn_join (by rw [hbs]) x)
    (of_eq (Q := (up (regionIn N.ptr N.A N.S N.K 1 bs) ⋆ T) ⋆ (JunkAt jh ⋆ (L ⋆ (LedgerRcpts γ (e + 1) GMap.empty ⋆
      (epTok γ (e + 1) Frac.one ⋆ G))))) (by simp only [H]; ac_rfl) h)
  exact bump_intro hw (of_eq (by simp only [BumpV.parts, L, G, w, Nat.add_zero]; ac_rfl) h)

/-- **A new bump allocator**: a free region of a held block, with its claim in the world `t`,
starts a ledger at epoch `0`, whose whole epoch token is the owner's. -/
theorem bump_start {b : BlockId} {q : Frac} {bs : Array Byte} (hb : N.ptr.block = some b) (h0 : 0 ≤ N.ptr.off)
    (hA : N.A + N.fin < 2 ^ 64) (hs : bs.size = N.cap) :
    EUpd (known b N.A ⋆ (pshare N.ptr q N.fin t ⋆ (up (regionIn N.ptr N.A N.S N.K 1 bs) ⋆
        pclaim N.ptr N.ptr.off.toNat N.fin t)))
      (FAssn.ex fun γ => bump t N γ 0 0 ⋆ epTok γ 0 Frac.one) := by
  let P := known b N.A ⋆ (pshare N.ptr q N.fin t ⋆ (up (regionIn N.ptr N.A N.S N.K 1 bs) ⋆
    pclaim N.ptr N.ptr.off.toNat N.fin t))
  refine EUpd.trans (EUpd.trans (EUpd.of_imp fun _ h => sep_comm (sep_emp.mpr h))
    (EUpd.of_upd (Upd.frame (R := P) (Upd.alloc t)))) (EUpd.ex fun γ => ?_)
  refine EUpd.trans (eac (Q := (gauthP γ 0 GMap.empty t ⋆ pclaim N.ptr N.ptr.off.toNat N.fin t) ⋆
      (epTok γ 0 Frac.one ⋆ (known b N.A ⋆ (pshare N.ptr q N.fin t ⋆ up (regionIn N.ptr N.A N.S N.K 1 bs)))))
    (by simp only [P]; ac_rfl)) (EUpd.trans (EUpd.frame EUpd.plendC) (EUpd.of_imp fun r h => ⟨γ, ?_⟩))
  let w : BumpV := ⟨bs, q, b, 0, GMap.empty, fun _ => none⟩
  have hw : BumpFacts N 0 w :=
    ⟨hb, h0, hA, Nat.zero_le _, by simpa [w] using hs, fun _ _ => rfl, fun _ _ h => (by cases h),
      fun x h1 h2 => absurd h2 (by omega), fun _ _ h => by cases h⟩
  have h := sep_mono_right (Q := FAssn.emp) (R := JunkAt (fun _ => none))
    (fun _ x => ⟨by rw [x.1]; rfl, x.2.1, x.2.2⟩) (sep_emp.mpr h)
  have e0 : N.ptr.add ((0 : Nat) : Int) = N.ptr := by simp [Ptr.add]
  exact bump_intro hw (of_eq (by
    simp only [BumpV.parts, w, e0, ledgerRcpts_empty, Nat.add_zero, Zig.sep_emp_eq]; ac_rfl) h)

/-- **The state witnesses its tag** (`FAllocInv.act`), when the region's world is active. -/
theorem bump_act {P : FAssn} {r : Res} (hw : Within (bump t N γ e ei) P) (hp : P r) (ht : Act r.gh.ls t) :
    Act r.gh.ls (some (γ, e)) := by
  obtain ⟨R, h⟩ := hw r hp
  obtain ⟨v, h⟩ := sep_ex.mp h
  exact act_gauthP (P := ((gauthP γ e v.M t ⋆ LedgerRcpts γ e v.M) ⋆ v.parts t N γ e ei) ⋆ R)
    (Within.sepL (Within.sepL (Within.sepL (Within.refl _)))) (sep_lift.mp (sep_assoc h)).2 ht

/-- **An abandoned region is junk**: a client that does not use its allocator again keeps the
region's bytes and forgets the ledger. -/
theorem bump_junk : EUpd (bump t N γ e ei) Junk :=
  EUpd.trans (EUpd.of_imp fun _ h => sep_emp.mpr h) (bump_elim fun v hv => by
    have hs : pshare N.ptr v.q N.fin t = bshare v.b v.q N.fin t :=
      funext fun _ => propext (pshare_iff hv.blk)
    refine EUpd.trans (eac (Q := gauthP γ e v.M t ⋆ (LedgerRcpts γ e v.M ⋆ (known v.b N.A ⋆
      (bshare v.b v.q N.fin t ⋆ (pclaim N.ptr (N.ptr.off.toNat + ei) N.fin (some (γ, e)) ⋆
      (pcrcpt N.ptr N.ptr.off.toNat N.fin γ e ⋆ (up (regionIn (N.ptr.add (ei : Int)) N.A N.S N.K 1 v.tail) ⋆
        JunkAt v.jh))))))) (by simp only [BumpV.parts, hs, Zig.sep_emp_eq]; ac_rfl)) ?_
    exact EUpd.gauthP_drop.trans <| EUpd.ledgerRcpts_drop.trans <| Auto.known_drop.trans <|
      EUpd.bshare_drop.trans <| pclaim_drop.trans <| (EUpd.dropL fun _ h => pcrcpt_ghost h).trans <|
      EUpd.of_imp fun _ h => junk_absorb (sep_mono_right (fun _ h => h.junk) h))

/-! ## What `fsym` reads from the atom -/

attribute [fsym_upd] bump_alloc bump_free_last bump_free_other bump_shrink_last bump_shrink_other
  bump_grow_last bump_reset bump_start bump_junk

/-- The region lies in a block below the address space's end, and the index lies in the region. -/
@[fsym_facts] theorem Auto.facts_bump : Auto.AtomFacts (bump t N γ e ei)
    ((∃ b, N.ptr.block = some b) ∧ 0 ≤ N.ptr.off ∧ ei ≤ N.cap ∧
      N.A + (N.ptr.off.toNat + N.cap) < 2 ^ 64) := fun _ ⟨v, h⟩ =>
  let hv := (sep_lift.mp h).1
  ⟨⟨v.b, hv.blk⟩, hv.off, hv.le, hv.addr⟩

/-- `bump_grant`, spelled out. -/
@[fsym_facts] theorem MemFacts.bump_gfrag {i n A : Nat} {p : Ptr} {q φ : Frac} {K : BlockKind} :
    MemFacts (bump t N γ e ei ⋆ gfrag γ e i (p, n, q, A, K, φ))
      (p.block = N.ptr.block ∧ A = N.A ∧ K.norm = N.K.norm ∧ N.ptr.off ≤ p.off ∧
        p.off.toNat + n ≤ N.ptr.off.toNat + N.cap) :=
  bump_grant

/-- The region's block has its address. -/
@[fsym_provider] theorem AddrOf.bump {b : BlockId} (hb : N.ptr.block = some b) :
    AddrOf b N.A (Zig.bump t N γ e ei) := fun m r rF hh ⟨v, h⟩ => by
  obtain ⟨hv, h⟩ := sep_lift.mp h
  obtain rfl : v.b = b := Option.some.inj (hv.blk.symm.trans hb)
  unfold BumpV.parts at h
  exact (AddrOf.known (A := N.A)).sepL m r rF hh (of_eq (sep_left_comm_eq _ _ _) h)

/-- The region's block reaches the region's end, when the region's world is active. -/
@[fsym_provider] theorem Reaches.bump {b : BlockId} {P : FAssn} (hb : N.ptr.block = some b)
    (hw : Within (Zig.bump t N γ e ei) P) (ha : Active t P) :
    Reaches b (N.ptr.off.toNat + N.cap) P := fun m r rF hh hp => by
  obtain ⟨R, h⟩ := hw r hp
  obtain ⟨v, h⟩ := sep_ex.mp h
  have h := (sep_lift.mp (sep_assoc h)).2
  unfold BumpV.parts at h
  obtain ⟨blk, h1, -, h2, -⟩ := hh.pshareW
    (Within.sepL (Within.sepR (Within.sepR (Within.sepL (Within.refl _))))) h hb (ha r hp)
  exact ⟨blk, h1, h2⟩

/-- The state's ledger is at its epoch, so its grants' tag is active. -/
@[fsym_provider] theorem Active.bump {P : FAssn} (hw : Within (Zig.bump t N γ e ei) P) (ha : Active t P) :
    Active (some (γ, e)) P := fun r hp => bump_act hw hp (ha r hp)

end Upd

/-! ## The allocator invariant -/

/-- **A bump allocator** at epoch `e` of the ledger `γ`: its own memory `hdr i` when its index word
holds `i`, next to the region at that index. A grant's token is the ledger's, its fee a part of the
epoch token, and its share and claim are tagged with the epoch. `hdr` witnesses the region's world
`t` as active (automatic for a region of the root world). -/
def bumpInv {w : Nat} (hdr : BitVec w → FAssn) (fits : Nat → Nat → Prop) (N : BumpBuf) (γ e : Nat)
    (t : STag := none) (hact : ∀ i r, hdr i r → Act r.gh.ls t := by intro _ _ _; exact Act.root) :
    FAllocInv where
  own := FAssn.ex fun i : BitVec w => hdr i ⋆ bump t N γ e i.toNat
  tok := ledgerTok γ e
  fee := epFee γ e
  fits := fits
  tag := some (γ, e)
  act := fun _ ⟨i, h⟩ => bump_act (Within.sepR (Within.refl _)) h <| by
    obtain ⟨r₁, r₂, -, rfl, h1, -⟩ := h
    exact (hact i r₁ h1).mono (Ghost.ls_add _ _)
  fee_add _ _ ha hb := epFee_add γ e ha hb

/-- **A bump allocator is a reset ledger** (`ZigLean/Sep/Alloc/ResetLedger.lean`); a grant goes
back by `bump_free_other`. -/
def bumpInv.ledger {w : Nat} {hdr : BitVec w → FAssn} {fits : Nat → Nat → Prop} {N : BumpBuf} {γ e : Nat}
    {t : STag} {hact : ∀ i r, hdr i r → Act r.gh.ls t} :
    ResetLedger (bumpInv hdr fits N γ e t hact) γ e where
  W := BitVec w × BumpV
  M x := x.2.M
  F x := BumpFacts N x.1.toNat x.2
  B x := hdr x.1 ⋆ x.2.parts t N γ e x.1.toNat
  t := t
  TF _ _ _ _ _ _ _ _ := True
  own_eq := funext fun r => propext
    ⟨fun ⟨i, h⟩ =>
      let ⟨v, h⟩ := sep_exR h
      ⟨(i, v), of_eq (by dsimp only; ac_rfl) h⟩,
     fun ⟨(i, v), h⟩ => ⟨i, sep_mono_right (fun _ x => ⟨v, x⟩) (of_eq (by dsimp only; ac_rfl) h)⟩⟩
  tok_eq := by
    funext p n k A S K q φ r
    exact propext ⟨fun h => sep_comm (sep_lift.mpr ⟨trivial, h⟩), fun h => (sep_lift.mp (sep_comm h)).2⟩
  fee_eq := rfl
  ret s k φ bs _ _ := by
    refine EUpd.ex fun i => ?_
    refine EUpd.trans (EUpd.of_imp (P' := FAssn.ex fun A => FAssn.ex fun S => FAssn.ex fun K => FAssn.ex fun q =>
      FAssn.ex fun j => pclaim s.ptr s.ptr.off.toNat (s.ptr.off.toNat + bs.size) (some (γ, e)) ⋆ (hdr i ⋆
        (bump t N γ e i.toNat ⋆ (gfrag γ e j (s.ptr, bs.size, q, A, K, φ) ⋆
          (up (regionIn s.ptr A S K (2 ^ k) bs) ⋆ pshare s.ptr q (s.ptr.off.toNat + bs.size) (some (γ, e)))))))
      fun _ h => ?_) (EUpd.exAll fun A => EUpd.exAll fun S => EUpd.exAll fun K => EUpd.exAll fun q =>
        EUpd.exAll fun j => EUpd.trans pclaim_drop (EUpd.trans (EUpd.frameL bump_free_other)
          (EUpd.of_imp fun _ h => sep_mono_left (fun _ x => ⟨i, x⟩) (sep_assoc' h))))
    obtain ⟨A, h⟩ := sep_exR h
    obtain ⟨S, h⟩ := sep_exR h
    obtain ⟨K, h⟩ := sep_exR h
    obtain ⟨q, h⟩ := sep_exR h
    have h := of_eq (Q := ledgerTok γ e s.ptr bs.size k A S K q φ ⋆ (pclaim s.ptr s.ptr.off.toNat
      (s.ptr.off.toNat + bs.size) (some (γ, e)) ⋆ (hdr i ⋆ (bump t N γ e i.toNat ⋆
        (up (regionIn s.ptr A S K (2 ^ k) bs) ⋆ pshare s.ptr q (s.ptr.off.toNat + bs.size) (some (γ, e)))))))
      (by simp only [bumpInv]; ac_rfl) h
    obtain ⟨j, h⟩ := sep_ex.mp h
    exact ⟨A, S, K, q, j, of_eq (by ac_rfl) h⟩

/-- The pointer `p` is into a held block, at an address that is a multiple of `a`: what a struct's
own memory does not say about the pointer to it, and code that asks for its address reads. -/
def alignedAt (p : Ptr) (a : Nat) : FAssn :=
  FAssn.ex fun b : BlockId => FAssn.ex fun A : Nat =>
    ⟪p.block = some b ∧ (A + p.off.toNat) % a = 0⟫ ⋆ known b A

/-- The requests a bump allocator with a `w`-bit index accepts: `n` bytes at alignment `2 ^ k` such
that the end of a padded grant, computed from any index of the region, is a `w`-bit number. A
request outside may overflow the computation, which a safe build checks. -/
@[fsym_arith] abbrev bumpFits (w : Nat) (N : BumpBuf) (n k : Nat) : Prop := N.cap + 2 ^ k + n ≤ 2 ^ w

/-- **What a new bump allocator takes**: its memory at the start index `0` (`hdr` is `hdr 0`) and
the whole free region of a held block of the root world, with its claim. -/
def bumpInit (hdr : FAssn) (N : BumpBuf) : FAssn :=
  FAssn.ex fun b : BlockId => FAssn.ex fun q : Frac => FAssn.ex fun bs : Array Byte =>
    ⟪N.ptr.block = some b ∧ 0 ≤ N.ptr.off ∧ N.A + N.fin < 2 ^ 64 ∧ bs.size = N.cap⟫ ⋆
      (hdr ⋆ (known b N.A ⋆ (pshare N.ptr q N.fin none ⋆ (up (regionIn N.ptr N.A N.S N.K 1 bs) ⋆
        pclaim N.ptr N.ptr.off.toNat N.fin none))))

/-- **A new bump allocator's state** from `bumpInit`, exactly: the memory at the index `0`, the
region free and the whole token of a new ledger's epoch `0` (`bump_start`). -/
theorem bumpInit_start {hdr : FAssn} {N : BumpBuf} :
    EUpd (bumpInit hdr N)
      (FAssn.ex fun γ => (hdr ⋆ bump none N γ 0 0) ⋆ epTok γ 0 Frac.one) :=
  EUpd.exAll fun _ => EUpd.exAll fun _ => EUpd.exAll fun _ => EUpd.lift fun ⟨hb, h0, hA, hs⟩ =>
    EUpd.trans (EUpd.frameL (bump_start hb h0 hA hs)) (EUpd.of_imp fun _ h =>
      have ⟨γ, h⟩ := sep_exR h
      ⟨γ, sep_assoc' h⟩)

/-- **Creation of a bump allocator** from `bumpInit`: its state with the whole fee of a new ledger
at epoch `0`, if the allocator accepts a request of one byte (a region ends at most `2 ^ 63` into
its block). The region may be empty: acceptance is not success. -/
@[fsym_upd] theorem bumpInv_create {w : Nat} {hdr : BitVec w → FAssn} {fits : Nat → Nat → Prop} {N : BumpBuf}
    {b : BlockId} {q : Frac} {bs : Array Byte} (hb : N.ptr.block = some b) (h0 : 0 ≤ N.ptr.off)
    (hA : N.A + N.fin < 2 ^ 64) (hs : bs.size = N.cap) (hf : N.cap ≤ 2 ^ 63 → fits 1 0) :
    EUpd (hdr 0 ⋆ (known b N.A ⋆ (pshare N.ptr q N.fin none ⋆ (up (regionIn N.ptr N.A N.S N.K 1 bs) ⋆
        pclaim N.ptr N.ptr.off.toNat N.fin none))))
      (FAssn.ex fun γ => (bumpInv hdr fits N γ 0).creationPost) := by
  refine EUpd.withFact (φ := N.cap ≤ 2 ^ 63) (fun m r rF hh h hsq => ?_) fun hc => ?_
  · have h := of_eq (Q := pshare N.ptr q N.fin none ⋆ (hdr 0 ⋆ (known b N.A ⋆
      (up (regionIn N.ptr N.A N.S N.K 1 bs) ⋆ pclaim N.ptr N.ptr.off.toNat N.fin none)))) (by ac_rfl) h
    obtain ⟨blk, hm, hl, hk, -⟩ := hh.bshare (sep_mono_left (fun _ => (pshare_iff hb).mp) h)
    have := hsq.2.2.2 b blk hm hl
    unfold BumpBuf.fin at hk
    omega
  · refine EUpd.trans (EUpd.frameL (bump_start hb h0 hA hs)) (EUpd.trans (EUpd.of_imp (P' := FAssn.ex fun γ =>
      (bumpInv hdr fits N γ 0).own ⋆ epTok γ 0 Frac.one) fun _ h => ?_) (EUpd.exAll fun γ =>
        EUpd.trans (bumpInv.ledger.creationPost ⟨1, 0, by decide, by decide, hf hc⟩)
          (EUpd.of_imp fun _ h => ⟨γ, h⟩)))
    obtain ⟨γ, h⟩ := sep_exR h
    exact ⟨γ, sep_mono_left (fun _ x => ⟨0, x⟩) (sep_assoc' h)⟩

end Zig

