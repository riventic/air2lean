import ZigLean.Sep.Alloc.ResetLedger
import ZigLean.Sep.Fsym.AutoRules
import ZigLean.Sep.Fsym.AutoClaims

/-!
# The bump-ledger family over a list of regions (P09, `docs/invariant-synthesis.md` §Layers, 3)

A **bump allocator** hands out grants from the front of a region and moves an index past them. It may
own several regions, the last one it got first: only the **head** is carved, the others are **sealed**
until a reset. `bumps L t vs γ e ei` is everything such an allocator owns of the regions `vs` besides
the head's own memory (its header words, the index among them): one ledger `γ` at epoch `e` for the
grants of every region (`ZigLean/Sep/Alloc/ResetLedger.lean`), the head's free tail `[ei, cap)` with
its claim, the receipt of each region's claim, the shares of the regions' blocks that are not lent to
grants, the sealed nodes' memory and the junk (padding, and what frees and shrinks of grants that are
not the last one gave back).

Everything about the module is in the **layout** `L : BumpLayout V` of its nodes `V`: a node's region
(`buf`), the share of its block that came with it (`q`), its pointer and its link word, and what else
the owner keeps with it (`hdr`). `t` is the tag of the world the regions came from (`none`, or a parent
allocator's epoch). A fixed buffer is the list of one node (`ZigLean/Sep/Inv/Bump.lean`); an arena over
a child allocator pushes a node per grant of its child.

| update | step |
|---|---|
| `bumps_alloc` | a grant is carved from the head behind padding, the index moves to its end |
| `bumps_free_last` | the last grant goes back, the index moves to its start |
| `bumps_free_other` | any grant goes back, its bytes become junk |
| `bumps_shrink_last`, `bumps_grow_last` | the last grant changes its length, the index moves with it |
| `bumps_shrink_other` | any grant gives back its end, which becomes junk |
| `bumps_grow_node` | the head's region grows in place, over the share that the state keeps of its block (`bumps_lent`) |
| `bumps_push` | a region whole joins the list as its head, the old head's tail becomes junk |
| `bumps_release` | the whole epoch token: no grant is out, every region is whole again, with its claim and its share, at the next epoch |
| `ledger_new`, `bumps_nil`, `bumps_first` | a new ledger, with no region or with its first one |
| `bumps_restart` | a ledger with no grant after a release (`noGrants`), with no region |

**Coverage** (`BumpFacts.cov`): every byte of a region is junk, a grant's or the head's tail.
**Accounting** (`BumpFacts.acct`): on every block, the shares the allocator keeps and the grants'
shares sum to the shares that came with the regions. With no grant out both give each region back
whole.
-/

namespace Zig

open FAssn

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

/-- The region's block. -/
def BumpBuf.blk (N : BumpBuf) : BlockId := N.ptr.block.getD 0

/-- What an allocator's nodes `V` look like (module doc). -/
structure BumpLayout (V : Type) where
  /-- The node's region. -/
  buf : V → BumpBuf
  /-- The share of the region's block that came with the region. -/
  q : V → Frac
  /-- The pointer that the previous node's link word holds. -/
  node : V → Ptr
  /-- The node's link word. -/
  link : V → Ptr
  /-- What else the owner keeps with a sealed node. -/
  hdr : V → FAssn
  /-- The nodes are linked: a sealed node's link word is owned. (A list of one node has none.) -/
  linked : Bool

/-- The nodes of `L` are linked, each link word in its region's block, before the region. -/
class BumpLayout.Linked {V : Type} (L : BumpLayout V) : Prop where
  on : L.linked = true
  blk : ∀ v, (L.link v).block = (L.buf v).ptr.block
  off : ∀ v, (L.link v).off + 8 ≤ (L.buf v).ptr.off

variable {V : Type}

/-- The link word of `v`, when the nodes `vs` follow it. -/
def BumpLayout.linkAt (L : BumpLayout V) (v : V) (vs : List V) : FAssn :=
  up (regionIn (L.link v) (L.buf v).A (L.buf v).S (L.buf v).K 8 (Enc.encode (vs.head?.map L.node)))

/-- The memory of the node `v`, which the nodes `vs` follow: what a sealed node holds, and what the
module holds of the head. -/
def BumpLayout.mem (L : BumpLayout V) (v : V) (vs : List V) : FAssn :=
  L.hdr v ⋆ if L.linked then L.linkAt v vs else emp

/-- The head's memory, which the module holds. -/
def BumpLayout.headMem (L : BumpLayout V) : List V → FAssn
  | [] => emp
  | v :: vs => L.mem v vs

/-- The sealed nodes `vs`: their memory and the receipts of their regions' claims. -/
def BumpLayout.sealed (L : BumpLayout V) (γ e : Nat) : List V → FAssn
  | [] => emp
  | v :: vs => (known (L.buf v).blk (L.buf v).A ⋆
      (pcrcpt (L.buf v).ptr (L.buf v).ptr.off.toNat (L.buf v).fin γ e ⋆ L.mem v vs)) ⋆ L.sealed γ e vs

/-- A grant lies in the regions: it starts in or after a region of its block, whose address and kind
label it has, and it ends in or before one. (For one region: it lies in the region.) -/
def BumpLayout.Has (L : BumpLayout V) (vs : List V) : GRegion → Prop
  | (p, n, _, A, K, _) =>
    (∃ v ∈ vs, p.block = (L.buf v).ptr.block ∧ A = (L.buf v).A ∧ K.norm = (L.buf v).K.norm ∧
      (L.buf v).ptr.off ≤ p.off) ∧
    ∃ v ∈ vs, p.block = (L.buf v).ptr.block ∧ p.off.toNat + n ≤ (L.buf v).fin

/-- The variables of the state: the head's free tail and its kept share, the other shares kept, a bound
of the used grant ids, the grant map and the junk. -/
structure BumpV where
  tail : Array Byte
  q : Frac
  pool : List Piece
  mN : Nat
  M : GMap
  jh : Heap

/-- The share that came with the region of a node. -/
def BumpLayout.lent (L : BumpLayout V) (v : V) : Piece := ((L.buf v).blk, L.q v, (L.buf v).fin)

/-- The shares that the allocator keeps. -/
def BumpV.kept (L : BumpLayout V) (w : BumpV) : List V → List Piece
  | [] => w.pool
  | v :: _ => ((L.buf v).blk, w.q, (L.buf v).fin) :: w.pool

/-- Where a byte of a region is: junk, a grant's, or in the head's free tail. -/
def BumpV.Avail (L : BumpLayout V) (vs : List V) (ei : Nat) (w : BumpV) (b : BlockId) (x : Nat) : Prop :=
  w.jh (b, x) ≠ none ∨ (∃ i, GrantHas b x (w.M i)) ∨
    ∃ v ∈ vs.head?, (L.buf v).ptr.block = some b ∧ (L.buf v).ptr.off.toNat + ei ≤ x ∧ x < (L.buf v).fin

/-- The facts of a region. -/
structure BumpBuf.Ok (N : BumpBuf) : Prop where
  blk : N.ptr.block = some N.blk
  off : 0 ≤ N.ptr.off
  addr : N.A + N.fin < 2 ^ 64
  kind : N.K ≠ .constGlobal

/-- The facts of the variables when the head's index is `ei`. -/
structure BumpFacts (L : BumpLayout V) (vs : List V) (ei : Nat) (w : BumpV) : Prop where
  ok : ∀ v ∈ vs, (L.buf v).Ok ∧ 0 < (L.q v).val
  agree : ∀ v ∈ vs, ∀ u ∈ vs, (L.buf v).ptr.block = (L.buf u).ptr.block →
    (L.buf v).A = (L.buf u).A ∧ (L.buf v).K.norm = (L.buf u).K.norm
  head : ∀ v ∈ vs.head?, ei ≤ (L.buf v).cap ∧ w.tail.size = (L.buf v).cap - ei
  fresh : ∀ i, w.mN ≤ i → w.M i = none
  grants : ∀ i g, w.M i = some g → L.Has vs g
  cov : ∀ v ∈ vs, ∀ x, (L.buf v).ptr.off.toNat ≤ x → x < (L.buf v).fin → w.Avail L vs ei (L.buf v).blk x
  lab : ∀ v ∈ vs, ∀ x c, w.jh ((L.buf v).blk, x) = some c → c.addr = (L.buf v).A ∧ c.kind.norm = (L.buf v).K.norm
  acct : ∀ b, sumOn b (w.kept L vs) + grantsOn b w.M w.mN = sumOn b (vs.map L.lent)
  reach : ∀ v ∈ vs.tail, ∃ q, ((L.buf v).blk, q, (L.buf v).fin) ∈ w.pool
  share : ∀ v ∈ vs.head?, w.q.val ≤ (L.q v).val

/-- The head's resources over the variables, without the ledger. -/
def BumpV.headParts (L : BumpLayout V) (t : STag) (γ e ei : Nat) (w : BumpV) : List V → FAssn
  | [] => emp
  | v :: _ => known (L.buf v).blk (L.buf v).A ⋆ (pshare (L.buf v).ptr w.q (L.buf v).fin t ⋆
      (up (regionIn ((L.buf v).ptr.add (ei : Int)) (L.buf v).A (L.buf v).S (L.buf v).K 1 w.tail) ⋆
        (pclaim (L.buf v).ptr ((L.buf v).ptr.off.toNat + ei) (L.buf v).fin (some (γ, e)) ⋆
          pcrcpt (L.buf v).ptr (L.buf v).ptr.off.toNat (L.buf v).fin γ e)))

/-- The resources over the variables, without the ledger. -/
def BumpV.parts (L : BumpLayout V) (t : STag) (γ e ei : Nat) (w : BumpV) (vs : List V) : FAssn :=
  w.headParts L t γ e ei vs ⋆ (L.sealed γ e vs.tail ⋆ (sharesL t w.pool ⋆ JunkAt w.jh))

/-- **The regions `vs` of a bump allocator, the head at index `ei`** (module doc). -/
@[fsym_atom] def bumps (L : BumpLayout V) (t : STag) (vs : List V) (γ e ei : Nat) : FAssn :=
  FAssn.ex fun w : BumpV => ⟪BumpFacts L vs ei w⟫ ⋆
    ((gauthP γ e w.M t ⋆ LedgerRcpts γ e w.M) ⋆ w.parts L t γ e ei vs)

section Upd

variable {L : BumpLayout V} {t : STag} {v : V} {vs : List V} {γ e ei : Nat}

/-- Rearrange a state. -/
theorem EUpd.of_ac {P Q : FAssn} (h : P = Q) : EUpd P Q := EUpd.of_imp fun _ => of_eq h

/-- Open `bumps` in an update's precondition. -/
theorem bumps_elim {R Q : FAssn} (h : ∀ w, BumpFacts L vs ei w →
    EUpd (((gauthP γ e w.M t ⋆ LedgerRcpts γ e w.M) ⋆ w.parts L t γ e ei vs) ⋆ R) Q) :
    EUpd (bumps L t vs γ e ei ⋆ R) Q :=
  EUpd.ex fun w => EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h) (EUpd.lift (h w))

theorem bumps_intro {R : FAssn} {w : BumpV} {r : Res} (hw : BumpFacts L vs ei w)
    (h : (((gauthP γ e w.M t ⋆ LedgerRcpts γ e w.M) ⋆ w.parts L t γ e ei vs) ⋆ R) r) :
    (bumps L t vs γ e ei ⋆ R) r :=
  sep_mono_left (fun _ x => ⟨w, sep_lift.mpr ⟨hw, x⟩⟩) h

/-- The grants' fractions on a block after the entry `i` of the map becomes `x`. -/
theorem grantsOn_set {b : BlockId} {M : GMap} {i n : Nat} {x : Option GRegion} (hi : i < n) :
    grantsOn b (M.set i x) n + grantOn b (M i) = grantsOn b M n + grantOn b x := by
  have h := esum_update (f := fun j => grantOn b (M j)) (g := fun j => grantOn b (M.set i x j))
    (fun j hj => by simp only [GMap.set_ne _ _ hj]) hi
  simp only [GMap.set_same] at h
  simp only [grantsOn]; grind

/-- An entry of the map has an id below the bound. -/
theorem BumpFacts.lt {w : BumpV} {i : Nat} {g : GRegion} (h : BumpFacts L vs ei w) (hM : w.M i = some g) :
    i < w.mN := Nat.lt_of_not_le fun hle => by rw [h.fresh i hle] at hM; cases hM

/-- A region of the head's block has the head's labels. -/
theorem BumpFacts.labels {w : BumpV} {p : Ptr} {n A : Nat} {K : BlockKind} {q φ : Frac}
    (h : BumpFacts L (v :: vs) ei w) (hg : L.Has (v :: vs) (p, n, q, A, K, φ)) (hb : p.block = (L.buf v).ptr.block) :
    A = (L.buf v).A ∧ K.norm = (L.buf v).K.norm := by
  obtain ⟨⟨u, hu, hub, hA, hK, -⟩, -⟩ := hg
  have := h.agree u hu v (List.mem_cons_self ..) (hub ▸ hb)
  exact ⟨hA.trans this.1, hK.trans this.2⟩

/-- **The facts after one step** of the entry `i` of the grant map, the head and its kept share, the
pool and the junk. The bytes of the old entry and of the old tail must be junk now, the new entry's or
the new tail's. -/
theorem BumpFacts.step {w w' : BumpV} {i ej : Nat} {x : Option GRegion} (h : BumpFacts L (v :: vs) ei w)
    (hM : w'.M = w.M.set i x) (hmN : w.mN ≤ w'.mN) (hi : i < w'.mN) (hle : ej ≤ (L.buf v).cap)
    (ht : w'.tail.size = (L.buf v).cap - ej) (hx : ∀ g, x = some g → L.Has (v :: vs) g)
    (hjh : ∀ l, w.jh l ≠ none → w'.jh l ≠ none)
    (hlab : ∀ l c, w'.jh l = some c → w.jh l = some c ∨ ∃ u ∈ v :: vs, (L.buf u).ptr.block = some l.1 ∧
      c.addr = (L.buf u).A ∧ c.kind.norm = (L.buf u).K.norm)
    (hold : ∀ b y, GrantHas b y (w.M i) → w'.jh (b, y) ≠ none ∨ GrantHas b y x ∨
      ((L.buf v).ptr.block = some b ∧ (L.buf v).ptr.off.toNat + ej ≤ y ∧ y < (L.buf v).fin))
    (htl : ∀ y, (L.buf v).ptr.off.toNat + ei ≤ y → y < (L.buf v).ptr.off.toNat + ej →
      w'.jh ((L.buf v).blk, y) ≠ none ∨ GrantHas (L.buf v).blk y x)
    (hacct : ∀ b, sumOn b (w'.kept L (v :: vs)) + grantOn b x = sumOn b (w.kept L (v :: vs)) + grantOn b (w.M i))
    (hpool : ∀ y ∈ w.pool, y ∈ w'.pool) (hq : w'.q.val ≤ w.q.val := by exact Rat.le_refl) :
    BumpFacts L (v :: vs) ej w' where
  ok := h.ok
  agree := h.agree
  head u hu := by cases hu; exact ⟨hle, ht⟩
  fresh j hj := by rw [hM, GMap.set_ne _ _ (by omega)]; exact h.fresh j (by omega)
  grants j g hj := by
    rw [hM] at hj
    by_cases e : j = i
    · subst e; rw [GMap.set_same] at hj; exact hx g hj
    · rw [GMap.set_ne _ _ e] at hj; exact h.grants j g hj
  cov u hu y h1 h2 := by
    have put : ∀ b, GrantHas b y x → ∃ j, GrantHas b y (w'.M j) := fun b hg =>
      ⟨i, by rw [hM, GMap.set_same]; exact hg⟩
    rcases h.cov u hu y h1 h2 with hj | ⟨j, hj⟩ | ⟨v', hv', hb, h3, h4⟩
    · exact .inl (hjh _ hj)
    · by_cases e : j = i
      · subst e
        rcases hold _ _ hj with h | h | h
        · exact .inl h
        · exact .inr (.inl (put _ h))
        · exact .inr (.inr ⟨v, rfl, h⟩)
      · exact .inr (.inl ⟨j, by rw [hM, GMap.set_ne _ _ e]; exact hj⟩)
    · cases hv'
      by_cases hy : y < (L.buf v).ptr.off.toNat + ej
      · have e : (L.buf v).blk = (L.buf u).blk :=
          Option.some.inj ((h.ok v (List.mem_cons_self ..)).1.blk.symm.trans hb)
        rcases htl y h3 hy with h | h
        · exact .inl (e ▸ h)
        · exact .inr (.inl (put _ (e ▸ h)))
      · exact .inr (.inr ⟨v, rfl, hb, by omega, h4⟩)
  lab u hu y c hc := by
    rcases hlab _ c hc with h' | ⟨u', hu', hb, hA, hK⟩
    · exact h.lab u hu y c h'
    · have := h.agree u' hu' u hu (hb.trans (h.ok u hu).1.blk.symm)
      exact ⟨hA.trans this.1, hK.trans this.2⟩
  acct b := by
    have e := grantsOn_set (b := b) (M := w.M) (x := x) hi
    have e' : grantsOn b w.M w'.mN = grantsOn b w.M w.mN :=
      (grantsOn_bound (fun j hj => h.fresh j (by omega)) h.fresh b)
    have := h.acct b
    have := hacct b
    rw [hM]; grind
  reach u hu := let ⟨q, hq⟩ := h.reach u hu; ⟨q, hpool _ hq⟩
  share u hu := Rat.le_trans hq (h.share u hu)

/-- The facts of an allocator with no region and no grant. -/
theorem empty_facts (jh : Heap) : BumpFacts L [] ei ⟨#[], Frac.one, [], 0, GMap.empty, jh⟩ where
  ok _ h := by cases h
  agree _ h := by cases h
  head _ h := by cases h
  fresh _ _ := rfl
  grants _ _ h := by cases h
  cov _ h := by cases h
  lab _ h := by cases h
  acct b := by simp only [BumpV.kept, sumOn, grantsOn, esum, List.map_nil]; grind
  reach _ h := by cases h
  share _ h := by cases h

/-- **The grant that a token names lies in the regions.** -/
theorem bumps_grant {i : Nat} {g : GRegion} : MemFacts (bumps L t vs γ e ei ⋆ gfrag γ e i g) (L.Has vs g) := by
  intro m r rF hh h hs
  obtain ⟨w, h⟩ := sep_ex.mp h
  obtain ⟨hw, h⟩ := sep_lift.mp (sep_assoc h)
  exact hw.grants i g (ledger_grant_fact (X := LedgerRcpts γ e w.M ⋆ w.parts L t γ e ei vs) m r rF hh
    (of_eq (by ac_rfl) h) hs)

/-- Open `bumps` next to a grant's token: the grant is in the map. -/
theorem bumps_elim_grant {i : Nat} {g : GRegion} {R Q : FAssn} (h : ∀ w, BumpFacts L vs ei w → w.M i = some g →
    EUpd (gauthP γ e w.M t ⋆ (gfrag γ e i g ⋆ (LedgerRcpts γ e w.M ⋆ (w.parts L t γ e ei vs ⋆ R)))) Q) :
    EUpd (bumps L t vs γ e ei ⋆ (gfrag γ e i g ⋆ R)) Q :=
  bumps_elim fun w hw => EUpd.trans (EUpd.of_ac (by ac_rfl)) (EUpd.withFact ledger_grant_fact (h w hw))

/-! ## The updates -/

/-- Pointers of one block are equal when their offsets are. -/
private theorem ptr_eq {p q : Ptr} (hb : p.block = q.block) (ho : p.off = q.off) : p = q := by
  cases p; cases q; simp_all

/-- A region with labels of the region's normal form is one with its labels. -/
private theorem relabel {p : Ptr} {a : Nat} {S S' : Nat} {K K' : BlockKind} {bs : Array Byte} {R : FAssn}
    {A : Nat} (hK : K'.norm = K.norm) :
    EUpd (up (regionIn p A S K a bs) ⋆ R) (up (regionIn p A S' K' a bs) ⋆ R) :=
  EUpd.frame (EUpd.relabel hK)

/-- What the updates of the head keep of the state besides the ledger, the head's share, tail and
tail claim, and the junk. -/
private def restOf (L : BumpLayout V) (t : STag) (v : V) (vs : List V) (γ e : Nat) (pool : List Piece) : FAssn :=
  known (L.buf v).blk (L.buf v).A ⋆ (pcrcpt (L.buf v).ptr (L.buf v).ptr.off.toNat (L.buf v).fin γ e ⋆
    (L.sealed γ e vs ⋆ sharesL t pool))

private theorem parts_cons {w : BumpV} : w.parts L t γ e ei (v :: vs) =
    (up (regionIn ((L.buf v).ptr.add (ei : Int)) (L.buf v).A (L.buf v).S (L.buf v).K 1 w.tail) ⋆ (JunkAt w.jh ⋆ (pshare (L.buf v).ptr w.q (L.buf v).fin t ⋆
      (pclaim (L.buf v).ptr ((L.buf v).ptr.off.toNat + ei) (L.buf v).fin (some (γ, e)) ⋆ restOf L t v vs γ e w.pool)))) := by
  simp only [BumpV.parts, BumpV.headParts, List.tail_cons, restOf]; ac_rfl

/-- **A grant is carved** from the head: the padding between the index and `p` joins the junk, half of
the kept share is lent at the grant's end against a receipt (`ledger_issue`), and the client's fee is
kept with it. The index moves to the grant's end `ej`. -/
theorem bumps_alloc {p : Ptr} {ej a : Nat} {φ : Frac} (hb : p.block = (L.buf v).ptr.block)
    (hlo : (L.buf v).ptr.off + ei ≤ p.off) (hhi : p.off.toNat ≤ (L.buf v).ptr.off.toNat + ej) (hcap : ej ≤ (L.buf v).cap)
    (hal : ((L.buf v).A + p.off.toNat) % a = 0) :
    EUpd (bumps L t (v :: vs) γ e ei ⋆ epFee γ e φ)
      (bumps L t (v :: vs) γ e ej ⋆ FAssn.ex fun bs : Array Byte => FAssn.ex fun q => FAssn.ex fun i =>
        ⟪bs.size = (L.buf v).ptr.off.toNat + ej - p.off.toNat⟫ ⋆
        (up (regionIn p (L.buf v).A (L.buf v).S (L.buf v).K a bs) ⋆ (gfrag γ e i (p, bs.size, q, (L.buf v).A, (L.buf v).K, φ) ⋆
          (pshare p q (p.off.toNat + bs.size) (some (γ, e)) ⋆
            pclaim p p.off.toNat (p.off.toNat + bs.size) (some (γ, e)))))) := by
  refine bumps_elim fun w hw => ?_
  have hv := hw.ok v (List.mem_cons_self ..)
  have h0 := hv.1.off
  have hsz := (hw.head v rfl).2
  -- the tail: the padding (`k` bytes), the grant (`n` bytes), the rest
  obtain ⟨k, hk⟩ : ∃ k, p.off.toNat = (L.buf v).ptr.off.toNat + ei + k := ⟨p.off.toNat - ((L.buf v).ptr.off.toNat + ei), by omega⟩
  obtain ⟨n, hn⟩ : ∃ n, (L.buf v).ptr.off.toNat + ej = p.off.toNat + n := ⟨_, (Nat.add_sub_cancel' hhi).symm⟩
  let rest := w.tail.extract k w.tail.size
  let bs := rest.extract 0 n
  have hrest : rest.size = (L.buf v).cap - ei - k := by simp only [rest, Array.size_extract]; omega
  have hbs : bs.size = n := by simp only [bs, Array.size_extract]; omega
  have ep : ((L.buf v).ptr.add (ei : Int)).add (k : Int) = p := ptr_eq hb.symm (by simp only [Ptr.add]; omega)
  have ew : p.add (n : Int) = (L.buf v).ptr.add (ej : Int) := ptr_eq hb (by simp only [Ptr.add]; omega)
  let F := pclaim (L.buf v).ptr ((L.buf v).ptr.off.toNat + ei) (L.buf v).fin (some (γ, e)) ⋆ restOf L t v vs γ e w.pool
  let GR := up (regionIn p (L.buf v).A (L.buf v).S (L.buf v).K a bs)
  let RT := up (regionIn ((L.buf v).ptr.add (ej : Int)) (L.buf v).A (L.buf v).S (L.buf v).K 1 (rest.extract n rest.size))
  refine EUpd.trans (EUpd.of_imp (P' := FAssn.ex fun jh' =>
      ⟪JunkGrew (L.buf v).ptr ei (ei + k) w.jh jh' ∧ JunkFrom (L.buf v).ptr (L.buf v).A (L.buf v).K w.jh jh'⟫ ⋆
        ((gauthP γ e w.M t ⋆ (pshare (L.buf v).ptr w.q (L.buf v).fin t ⋆ (LedgerRcpts γ e w.M ⋆ epFee γ e φ))) ⋆
          (JunkAt jh' ⋆ (GR ⋆ (RT ⋆ F))))) fun r h => ?_) (EUpd.exAll fun jh' => EUpd.lift fun ⟨hg, hf⟩ => ?_)
  · have h := of_eq (Q := up (regionIn ((L.buf v).ptr.add (ei : Int)) (L.buf v).A (L.buf v).S (L.buf v).K 1 w.tail) ⋆ (JunkAt w.jh ⋆
        ((gauthP γ e w.M t ⋆ (pshare (L.buf v).ptr w.q (L.buf v).fin t ⋆ (LedgerRcpts γ e w.M ⋆ epFee γ e φ))) ⋆ F)))
      (by simp only [parts_cons, F]; ac_rfl) h
    have h := sep_mono_left (Q := up (regionIn ((L.buf v).ptr.add (ei : Int)) (L.buf v).A (L.buf v).S (L.buf v).K 1 (w.tail.extract 0 k)) ⋆
        (GR ⋆ RT)) (fun _ x => by
      have x := up_regionIn_split (k := k) (a' := a) (by omega) (by
        simp only [Ptr.add]; rw [show (L.buf v).A + ((L.buf v).ptr.off + (ei : Int)).toNat + k = (L.buf v).A + p.off.toNat by omega]
        exact hal) x
      rw [ep] at x
      refine sep_mono_right (fun _ y => ?_) x
      have y := up_regionIn_split (k := n) (a' := 1) (show n ≤ rest.size by omega) (Nat.mod_one _) y
      rw [ew] at y; exact y) h
    obtain ⟨jh', hg, hf, h⟩ := junk_grew (p := (L.buf v).ptr) (q := (L.buf v).ptr.add (ei : Int)) (A := (L.buf v).A) (S := (L.buf v).S)
      (K := (L.buf v).K) (a := 1) (bs := w.tail.extract 0 k) (jh := w.jh) (lo := ei) h0 rfl rfl
      (R := GR ⋆ (RT ⋆ ((gauthP γ e w.M t ⋆ (pshare (L.buf v).ptr w.q (L.buf v).fin t ⋆ (LedgerRcpts γ e w.M ⋆
        epFee γ e φ))) ⋆ F))) (of_eq (by ac_rfl) h)
    rw [show ei + (w.tail.extract 0 k).size = ei + k by simp only [Array.size_extract]; omega] at hg
    exact ⟨jh', sep_lift.mpr ⟨⟨hg, hf⟩, of_eq (by ac_rfl) h⟩⟩
  refine EUpd.trans (EUpd.frame (ledger_issue (i := w.mN) (A := (L.buf v).A) (K := (L.buf v).K) (n := n) (p := p)
    (hw.fresh _ (Nat.le_refl _)) hv.1.blk (hb.trans hv.1.blk) (by unfold BumpBuf.fin; omega))) ?_
  -- the padding's claim is forgotten, the grant's is carved
  let g : GRegion := (p, n, w.q.half, (L.buf v).A, (L.buf v).K, φ)
  let w' : BumpV := ⟨rest.extract n rest.size, w.q.half, w.pool, w.mN + 1, w.M.set w.mN (some g), jh'⟩
  have hcl : pclaim (L.buf v).ptr ((L.buf v).ptr.off.toNat + ei) (L.buf v).fin (some (γ, e)) =
      (pclaim (L.buf v).ptr ((L.buf v).ptr.off.toNat + ei) p.off.toNat (some (γ, e)) ⋆
        (pclaim p p.off.toNat (p.off.toNat + n) (some (γ, e)) ⋆
          pclaim (L.buf v).ptr ((L.buf v).ptr.off.toNat + ej) (L.buf v).fin (some (γ, e)))) := by
    rw [pclaim_rebase hb, ← hn, pclaim_split (by omega) (by unfold BumpBuf.fin; omega),
      pclaim_split (by omega) (by unfold BumpBuf.fin; omega)]
  refine EUpd.trans (EUpd.of_ac (Q := pclaim (L.buf v).ptr ((L.buf v).ptr.off.toNat + ei) p.off.toNat (some (γ, e)) ⋆
    ((((gauthP γ e w'.M t ⋆ LedgerRcpts γ e w'.M) ⋆ w'.parts L t γ e ej (v :: vs))) ⋆
      (GR ⋆ (gfrag γ e w.mN g ⋆ (pshare p w.q.half (p.off.toNat + n) (some (γ, e)) ⋆
        pclaim p p.off.toNat (p.off.toNat + n) (some (γ, e)))))))
    (by simp only [F, hcl, parts_cons, w', RT, g]; ac_rfl)) (EUpd.trans pclaim_drop ?_)
  have hself : v ∈ v :: vs := List.mem_cons_self ..
  have hw' : BumpFacts L (v :: vs) ej w' := hw.step (i := w.mN) (x := some g) rfl (Nat.le_succ _)
    (Nat.lt_succ_self _) hcap (by simp only [w', Array.size_extract]; omega)
    (fun _ h => by
      cases h
      exact ⟨⟨v, hself, hb, rfl, rfl, by omega⟩, v, hself, hb, by unfold BumpBuf.fin; omega⟩) hg.1
    (fun l c h => (hf l c h).imp_right fun h => ⟨v, hself, h.1, h.2.1, by rw [h.2.2]⟩)
    (fun b y h => by rw [hw.fresh _ (Nat.le_refl _)] at h; exact h.elim)
    (fun y h1 h2 => if h : y < p.off.toNat then .inl (hg.2 _ _ hv.1.blk (by omega) (by omega))
      else .inr ⟨hb.trans hv.1.blk, by omega, by omega⟩)
    (fun b => by
      have : (w.q.half.val + w.q.half.val : Rat) = w.q.val := congrArg Frac.val (Frac.half_add_half w.q)
      simp only [w', BumpV.kept, sumOn, hw.fresh _ (Nat.le_refl _), grantOn, g, hb.trans hv.1.blk, Option.some.injEq]
      split <;> grind) (fun _ h => h) (by
      have : (w.q.half.val + w.q.half.val : Rat) = w.q.val := congrArg Frac.val (Frac.half_add_half w.q)
      have := w.q.half.nonneg
      simp only [w']; grind)
  exact EUpd.of_imp fun _ h => bumps_intro hw' (sep_mono_right (fun _ x =>
      ⟨bs, w.q.half, w.mN, sep_lift.mpr ⟨by omega, by rw [hbs]; exact x⟩⟩) h)

/-- The ghost part of a `free`: the grant's share goes back against its receipt into the pool, the
grant is retired, its fee comes back. -/
private theorem ledger_back {i n A : Nat} {M : GMap} {p : Ptr} {q φ : Frac} {K : BlockKind} {b : BlockId}
    {pool : List Piece} (hb : p.block = some b) :
    EUpd (gauthP γ e M t ⋆ (gfrag γ e i (p, n, q, A, K, φ) ⋆ (pshare p q (p.off.toNat + n) (some (γ, e)) ⋆
        (LedgerRcpts γ e M ⋆ sharesL t pool))))
      (FAssn.ex fun k => (gauthP γ e (M.set i none) t ⋆ LedgerRcpts γ e (M.set i none)) ⋆
        (sharesL t ((b, q, k) :: pool) ⋆ epFee γ e φ)) := by
  refine EUpd.trans (EUpd.of_ac (Q := (gauthP γ e M t ⋆ (gfrag γ e i (p, n, q, A, K, φ) ⋆
    (pshare p q (p.off.toNat + n) (some (γ, e)) ⋆ LedgerRcpts γ e M))) ⋆ sharesL t pool)
    (by ac_rfl)) (EUpd.trans (EUpd.frame ledger_return) ?_)
  refine EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h) (EUpd.ex fun b' => EUpd.ex fun k => ?_)
  refine EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h) (EUpd.lift fun hpb => ?_)
  obtain rfl : b = b' := Option.some.inj (hb.symm.trans hpb)
  exact EUpd.of_imp fun _ h => ⟨k, of_eq (by simp only [sharesL]; ac_rfl) h⟩

/-- Open the bytes of a given size that an update takes. (The size is a fact of the update's
precondition, so the planner carves them out of a larger region that the state holds.) -/
private theorem sized_elim {F : Array Byte → FAssn} {c : Nat} {X Y Z Q : FAssn}
    (h : ∀ bs, bs.size = c → EUpd (X ⋆ (Y ⋆ (F bs ⋆ Z))) Q) :
    EUpd (X ⋆ (Y ⋆ ((FAssn.ex fun bs : Array Byte => ⟪bs.size = c⟫ ⋆ F bs) ⋆ Z))) Q :=
  EUpd.trans (EUpd.of_ac (Q := (FAssn.ex fun bs : Array Byte => ⟪bs.size = c⟫ ⋆ F bs) ⋆ (X ⋆ (Y ⋆ Z)))
      (by ac_rfl))
    (EUpd.ex fun bs => EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h)
      (EUpd.lift fun hs => EUpd.trans (EUpd.of_ac (by ac_rfl)) (h bs hs)))

/-- Bytes at the end of the used part, with their claim, join the tail. -/
private theorem tail_back {N : BumpBuf} {ej a S lo hi : Nat} {K : BlockKind} {p p' : Ptr} {tl tail : Array Byte}
    {c : STag} (h0 : 0 ≤ N.ptr.off) (hp : p.block = N.ptr.block) (hb : p'.block = N.ptr.block)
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
      (FAssn.ex fun jh' => ⟪JunkGrew p lo (lo + tl.size) jh jh' ∧ JunkFrom p A K jh jh'⟫ ⋆ (JunkAt jh' ⋆ R)) :=
  EUpd.of_imp fun _ h =>
    let ⟨jh', hg, hf, h⟩ := junk_grew hp0 hb ho h
    ⟨jh', sep_lift.mpr ⟨⟨hg, hf⟩, h⟩⟩

/-- The block of a grant, with its offset and the labels of its bytes for the junk. -/
theorem BumpFacts.grant {w : BumpV} {i : Nat} {p : Ptr} {n A : Nat} {K : BlockKind} {q φ : Frac}
    (h : BumpFacts L vs ei w) (hM : w.M i = some (p, n, q, A, K, φ)) :
    ∃ b, p.block = some b ∧ 0 ≤ p.off ∧ ∃ u ∈ vs, (L.buf u).ptr.block = some b ∧ A = (L.buf u).A ∧
      K.norm = (L.buf u).K.norm := by
  obtain ⟨⟨u, hu, hb, hA, hK, ho⟩, -⟩ := h.grants _ _ hM
  have := (h.ok u hu).1
  exact ⟨_, hb.trans this.blk, Int.le_trans this.off ho, u, hu, this.blk, hA, hK⟩

/-- A re-pointed grant (same start and labels) lies in the regions if its end does. -/
theorem BumpLayout.Has.repoint {p : Ptr} {n n' A : Nat} {K : BlockKind} {q φ : Frac}
    (h : L.Has vs (p, n, q, A, K, φ)) {u : V} (hu : u ∈ vs) (hb : p.block = (L.buf u).ptr.block)
    (hn : p.off.toNat + n' ≤ (L.buf u).fin) : L.Has vs (p, n', q, A, K, φ) := ⟨h.1, u, hu, hb, hn⟩

/-- **The last grant goes back**: its bytes and claim join the tail, the index moves back to its
start. -/
theorem bumps_free_last {i A S a : Nat} {p : Ptr} {q φ : Frac} {K : BlockKind} {bs : Array Byte}
    {c : BlockId} (hpc : p.block = some c) (hvc : (L.buf v).ptr.block = some c)
    (hlast : p.off.toNat + bs.size = (L.buf v).ptr.off.toNat + ei)
    (hst : (L.buf v).ptr.off.toNat ≤ p.off.toNat) :
    EUpd (bumps L t (v :: vs) γ e ei ⋆ (gfrag γ e i (p, bs.size, q, A, K, φ) ⋆ (up (regionIn p A S K a bs) ⋆
        (pshare p q (p.off.toNat + bs.size) (some (γ, e)) ⋆
          pclaim p p.off.toNat (p.off.toNat + bs.size) (some (γ, e))))))
      (bumps L t (v :: vs) γ e (ei - bs.size) ⋆ epFee γ e φ) := by
  have hb := hpc.trans hvc.symm
  obtain ⟨ej, hej⟩ : ∃ ej, ej = ei - bs.size := ⟨_, rfl⟩
  rw [← hej]
  replace hej : (L.buf v).ptr.off.toNat + ej = p.off.toNat := by omega
  refine bumps_elim_grant fun w hw hM => ?_
  obtain ⟨rfl, hK⟩ := hw.labels (hw.grants _ _ hM) hb
  obtain ⟨b, hpb, hp0, -⟩ := hw.grant hM
  have hv := (hw.ok v (List.mem_cons_self ..)).1
  have h0 := hv.off
  have hle := (hw.head v rfl).1
  have hsz := (hw.head v rfl).2
  let F := known (L.buf v).blk (L.buf v).A ⋆ (pcrcpt (L.buf v).ptr (L.buf v).ptr.off.toNat (L.buf v).fin γ e ⋆ (JunkAt w.jh ⋆
    (pshare (L.buf v).ptr w.q (L.buf v).fin t ⋆ L.sealed γ e vs)))
  refine EUpd.trans (EUpd.of_ac (Q := (gauthP γ e w.M t ⋆ (gfrag γ e i (p, bs.size, q, (L.buf v).A, K, φ) ⋆
      (pshare p q (p.off.toNat + bs.size) (some (γ, e)) ⋆ (LedgerRcpts γ e w.M ⋆ sharesL t w.pool)))) ⋆
      ((up (regionIn p (L.buf v).A S K a bs) ⋆ (up (regionIn ((L.buf v).ptr.add (ei : Int)) (L.buf v).A (L.buf v).S (L.buf v).K 1 w.tail) ⋆
        (pclaim p p.off.toNat (p.off.toNat + bs.size) (some (γ, e)) ⋆
          pclaim (L.buf v).ptr ((L.buf v).ptr.off.toNat + ei) (L.buf v).fin (some (γ, e))))) ⋆ F))
    (by simp only [parts_cons, restOf, F]; ac_rfl)) ?_
  refine EUpd.trans (EUpd.frame (ledger_back hpb)) (EUpd.trans (EUpd.frameL (EUpd.frame
    (tail_back (ej := ej) h0 hb hb (by omega) (by omega) hlast (by omega) hle hK))) (EUpd.of_imp fun _ h => ?_))
  obtain ⟨k, h⟩ := sep_ex.mp h
  let w' : BumpV := ⟨bs ++ w.tail, w.q, (b, q, k) :: w.pool, w.mN, w.M.set i none, w.jh⟩
  have hw' : BumpFacts L (v :: vs) ej w' := hw.step (i := i) (x := none) rfl (Nat.le_refl _) (hw.lt hM)
    (by omega) (by simp only [w', Array.size_append]; omega) (fun _ h => by cases h) (fun _ h => h)
    (fun _ _ h => .inl h)
    (fun c y h => by
      rw [hM] at h; obtain ⟨h1, h2, h3⟩ := h
      exact .inr (.inr ⟨hb ▸ h1, by omega, by unfold BumpBuf.fin; omega⟩))
    (fun y h1 h2 => absurd h2 (by omega))
    (fun c => by
      simp only [w', BumpV.kept, sumOn, hM, grantOn, hpb, Option.some.injEq]; split <;> split <;> grind)
    (fun _ h => List.mem_cons_of_mem _ h)
  exact bumps_intro hw' (of_eq (by simp only [parts_cons, restOf, F, w']; ac_rfl) h)

/-- **Any grant goes back**: its bytes join the junk. (Its claim is not needed: `fsym` forgets
it.) -/
theorem bumps_free_other {i A S a : Nat} {p : Ptr} {q φ : Frac} {K : BlockKind} {bs : Array Byte} :
    EUpd (bumps L t vs γ e ei ⋆ (gfrag γ e i (p, bs.size, q, A, K, φ) ⋆ (up (regionIn p A S K a bs) ⋆
        pshare p q (p.off.toNat + bs.size) (some (γ, e)))))
      (bumps L t vs γ e ei ⋆ epFee γ e φ) := by
  refine bumps_elim_grant fun w hw hM => ?_
  obtain ⟨b, hpb, hp0, u, hu, hub, hA, hK⟩ := hw.grant hM
  cases vs with
  | nil => cases hu
  | cons v vs =>
  have hle := hw.head v rfl
  let F := pshare (L.buf v).ptr w.q (L.buf v).fin t ⋆ (up (regionIn ((L.buf v).ptr.add (ei : Int)) (L.buf v).A (L.buf v).S (L.buf v).K 1 w.tail) ⋆
    (pclaim (L.buf v).ptr ((L.buf v).ptr.off.toNat + ei) (L.buf v).fin (some (γ, e)) ⋆ (known (L.buf v).blk (L.buf v).A ⋆
      (pcrcpt (L.buf v).ptr (L.buf v).ptr.off.toNat (L.buf v).fin γ e ⋆ L.sealed γ e vs))))
  refine EUpd.trans (EUpd.of_ac (Q := (up (regionIn p A S K a bs) ⋆ JunkAt w.jh) ⋆ ((gauthP γ e w.M t ⋆
      (gfrag γ e i (p, bs.size, q, A, K, φ) ⋆ (pshare p q (p.off.toNat + bs.size) (some (γ, e)) ⋆
        (LedgerRcpts γ e w.M ⋆ sharesL t w.pool)))) ⋆ F))
    (by simp only [parts_cons, restOf, F]; ac_rfl)) ?_
  refine EUpd.trans (junk_give (p := p) (lo := 0) hp0 rfl (by omega))
    (EUpd.exAll fun jh' => EUpd.lift fun ⟨hg, hf⟩ => ?_)
  refine EUpd.trans (EUpd.frameL (EUpd.frame (ledger_back hpb))) (EUpd.of_imp fun _ h => ?_)
  obtain ⟨k, h⟩ := sep_ex.mp (of_eq (sep_left_comm_eq _ _ _) h)
  let w' : BumpV := ⟨w.tail, w.q, (b, q, k) :: w.pool, w.mN, w.M.set i none, jh'⟩
  have hw' : BumpFacts L (v :: vs) ei w' := hw.step (i := i) (x := none) rfl (Nat.le_refl _) (hw.lt hM)
    hle.1 hle.2 (fun _ h => by cases h) hg.1
    (fun l c h => (hf l c h).imp_right fun h => ⟨u, hu, hub.trans (hpb ▸ h.1), h.2.1.trans hA, by rw [h.2.2, hK]⟩)
    (fun c y h => by rw [hM] at h; obtain ⟨h1, h2, h3⟩ := h; exact .inl (hg.2 _ _ h1 (by omega) (by omega)))
    (fun y h1 h2 => absurd h2 (by omega))
    (fun c => by
      simp only [w', BumpV.kept, sumOn, hM, grantOn, hpb, Option.some.injEq]; split <;> split <;> grind)
    (fun _ h => List.mem_cons_of_mem _ h)
  exact bumps_intro hw' (of_eq (by simp only [parts_cons, restOf, F, w']; ac_rfl) h)

/-- The accounting of a step that keeps a grant's fraction and the shares. -/
private theorem acct_same {w w' : BumpV} {i n n' A A' : Nat} {p : Ptr} {q φ : Frac} {K K' : BlockKind}
    (hM : w.M i = some (p, n, q, A, K, φ)) (hq : w'.q = w.q) (hp : w'.pool = w.pool) (b : BlockId) :
    sumOn b (w'.kept L (v :: vs)) + grantOn b (some (p, n', q, A', K', φ)) =
      sumOn b (w.kept L (v :: vs)) + grantOn b (w.M i) := by
  simp only [BumpV.kept, hM, grantOn, hq, hp]

/-- **The last grant shrinks** to `n` bytes: the released bytes and their claim join the tail, the
index moves back to the grant's new end. `q'` is the client's part of the grant's share. -/
theorem bumps_shrink_last {i A S n len : Nat} {p : Ptr} {q q' φ : Frac} {K : BlockKind}
    {c : BlockId} (hpc : p.block = some c) (hvc : (L.buf v).ptr.block = some c)
    (hlast : p.off.toNat + len = (L.buf v).ptr.off.toNat + ei)
    (hst : (L.buf v).ptr.off.toNat ≤ p.off.toNat + n) (hn : n ≤ len) :
    EUpd (bumps L t (v :: vs) γ e ei ⋆ (gfrag γ e i (p, len, q, A, K, φ) ⋆ ((FAssn.ex fun tl : Array Byte =>
        ⟪tl.size = len - n⟫ ⋆ up (regionIn (p.add (n : Int)) A S K 1 tl)) ⋆
          (pshare p q' (p.off.toNat + len) (some (γ, e)) ⋆
            pclaim p (p.off.toNat + n) (p.off.toNat + len) (some (γ, e))))))
      (bumps L t (v :: vs) γ e (ei - (len - n)) ⋆ (gfrag γ e i (p, n, q, A, K, φ) ⋆
        pshare p q' (p.off.toNat + n) (some (γ, e)))) := by
  have hb := hpc.trans hvc.symm
  obtain ⟨ej, hej⟩ : ∃ ej, ej = ei - (len - n) := ⟨_, rfl⟩
  rw [← hej]
  replace hej : (L.buf v).ptr.off.toNat + ej = p.off.toNat + n := by omega
  refine sized_elim fun tl htl => ?_
  refine bumps_elim_grant fun w hw hM => ?_
  have hg := hw.grants _ _ hM
  obtain ⟨rfl, hK⟩ := hw.labels hg hb
  obtain ⟨b, hpb, hp0, -⟩ := hw.grant hM
  have hv := (hw.ok v (List.mem_cons_self ..)).1
  have h0 := hv.off
  have hle := (hw.head v rfl).1
  have hsz := (hw.head v rfl).2
  let F := pshare (L.buf v).ptr w.q (L.buf v).fin t ⋆ (JunkAt w.jh ⋆ restOf L t v vs γ e w.pool)
  refine EUpd.trans (EUpd.of_ac (Q := (gauthP γ e w.M t ⋆ (gfrag γ e i (p, len, q, (L.buf v).A, K, φ) ⋆
      (pshare p q' (p.off.toNat + len) (some (γ, e)) ⋆ LedgerRcpts γ e w.M))) ⋆
      ((up (regionIn (p.add (n : Int)) (L.buf v).A S K 1 tl) ⋆ (up (regionIn ((L.buf v).ptr.add (ei : Int)) (L.buf v).A (L.buf v).S (L.buf v).K 1 w.tail) ⋆
        (pclaim p (p.off.toNat + n) (p.off.toNat + len) (some (γ, e)) ⋆
          pclaim (L.buf v).ptr ((L.buf v).ptr.off.toNat + ei) (L.buf v).fin (some (γ, e))))) ⋆ F))
    (by simp only [parts_cons, F]; ac_rfl)) ?_
  refine EUpd.trans (EUpd.frame (ledger_shrink (n' := n) (by omega))) (EUpd.trans (EUpd.frameL (EUpd.frame
    (tail_back (ej := ej) h0 hb hb (by simp only [Ptr.add]; omega) hej.symm hlast (by omega) hle hK)))
    (EUpd.of_imp fun _ h => ?_))
  let g : GRegion := (p, n, q, (L.buf v).A, K, φ)
  let w' : BumpV := ⟨tl ++ w.tail, w.q, w.pool, w.mN, w.M.set i (some g), w.jh⟩
  have hw' : BumpFacts L (v :: vs) ej w' := hw.step (i := i) (x := some g) rfl (Nat.le_refl _) (hw.lt hM)
    (by omega) (by simp only [w', Array.size_append]; omega)
    (fun _ h => by cases h; exact hg.repoint (List.mem_cons_self ..) hb (by unfold BumpBuf.fin; omega)) (fun _ h => h)
    (fun _ _ h => .inl h)
    (fun c y h => by
      rw [hM] at h; obtain ⟨h1, h2, h3⟩ := h
      exact if hy : y < p.off.toNat + n then .inr (.inl ⟨h1, h2, hy⟩)
        else .inr (.inr ⟨hb ▸ h1, by omega, by unfold BumpBuf.fin; omega⟩))
    (fun y h1 h2 => absurd h2 (by omega)) (acct_same hM rfl rfl) (fun _ h => h)
  exact bumps_intro hw' (of_eq (by simp only [parts_cons, F, w', g]; ac_rfl) h)

/-- **Any grant shrinks** to `n` bytes: the released bytes join the junk. (Their claim is not
needed: `fsym` forgets it.) -/
theorem bumps_shrink_other {i A S n len : Nat} {p : Ptr} {q q' φ : Frac} {K : BlockKind} (hn : n ≤ len) :
    EUpd (bumps L t vs γ e ei ⋆ (gfrag γ e i (p, len, q, A, K, φ) ⋆ ((FAssn.ex fun tl : Array Byte =>
        ⟪tl.size = len - n⟫ ⋆ up (regionIn (p.add (n : Int)) A S K 1 tl)) ⋆
          pshare p q' (p.off.toNat + len) (some (γ, e)))))
      (bumps L t vs γ e ei ⋆ (gfrag γ e i (p, n, q, A, K, φ) ⋆ pshare p q' (p.off.toNat + n) (some (γ, e)))) := by
  refine sized_elim fun tl htl => ?_
  refine bumps_elim_grant fun w hw hM => ?_
  have hgr := hw.grants _ _ hM
  obtain ⟨b, hpb, hp0, u, hu, hub, hA, hK⟩ := hw.grant hM
  cases vs with
  | nil => cases hu
  | cons v vs =>
  have hle := hw.head v rfl
  let F := pshare (L.buf v).ptr w.q (L.buf v).fin t ⋆ (up (regionIn ((L.buf v).ptr.add (ei : Int)) (L.buf v).A (L.buf v).S (L.buf v).K 1 w.tail) ⋆
    (pclaim (L.buf v).ptr ((L.buf v).ptr.off.toNat + ei) (L.buf v).fin (some (γ, e)) ⋆ restOf L t v vs γ e w.pool))
  refine EUpd.trans (EUpd.of_ac (Q := (up (regionIn (p.add (n : Int)) A S K 1 tl) ⋆ JunkAt w.jh) ⋆ ((gauthP γ e w.M t ⋆
      (gfrag γ e i (p, len, q, A, K, φ) ⋆ (pshare p q' (p.off.toNat + len) (some (γ, e)) ⋆
        LedgerRcpts γ e w.M))) ⋆ F))
    (by simp only [parts_cons, F]; ac_rfl)) ?_
  refine EUpd.trans (junk_give (p := p) (lo := n) hp0 rfl rfl)
    (EUpd.exAll fun jh' => EUpd.lift fun ⟨hg, hf⟩ => ?_)
  let g : GRegion := (p, n, q, A, K, φ)
  let w' : BumpV := ⟨w.tail, w.q, w.pool, w.mN, w.M.set i (some g), jh'⟩
  have hw' : BumpFacts L (v :: vs) ei w' := hw.step (i := i) (x := some g) rfl (Nat.le_refl _) (hw.lt hM)
    hle.1 hle.2
    (fun _ h => by
      cases h; obtain ⟨u', hu', hb', hn'⟩ := hgr.2
      exact hgr.repoint hu' hb' (by omega)) hg.1
    (fun l c h => (hf l c h).imp_right fun h => ⟨u, hu, hub.trans (hpb ▸ h.1), h.2.1.trans hA, by rw [h.2.2, hK]⟩)
    (fun c y h => by
      rw [hM] at h; obtain ⟨h1, h2, h3⟩ := h
      exact if hy : y < p.off.toNat + n then .inr (.inl ⟨h1, h2, hy⟩)
        else .inl (hg.2 _ _ h1 (by omega) (by omega)))
    (fun y h1 h2 => absurd h2 (by omega)) (acct_same hM rfl rfl) (fun _ h => h)
  exact EUpd.trans (EUpd.frameL (EUpd.frame (ledger_shrink (n' := n) (by omega)))) (EUpd.of_imp fun _ h =>
    bumps_intro hw' (of_eq (by simp only [parts_cons, F, w', g]; ac_rfl) h))

/-- **The last grant grows** to `n` bytes: the first bytes of the tail and their claim are the
client's, its part `q'` of the grant's share is lent again at the new end (`ledger_regrow`), the
index moves to the grant's new end. -/
theorem bumps_grow_last {i A n len : Nat} {p : Ptr} {q q' φ : Frac} {K : BlockKind}
    {c : BlockId} (hpc : p.block = some c) (hvc : (L.buf v).ptr.block = some c)
    (hlast : p.off.toNat + len = (L.buf v).ptr.off.toNat + ei)
    (hn : len ≤ n) (hcap : ei + (n - len) ≤ (L.buf v).cap) (hq : q'.val ≤ q.val) :
    EUpd (bumps L t (v :: vs) γ e ei ⋆ (gfrag γ e i (p, len, q, A, K, φ) ⋆
        pshare p q' (p.off.toNat + len) (some (γ, e))))
      (bumps L t (v :: vs) γ e (ei + (n - len)) ⋆ (gfrag γ e i (p, n, q, A, K, φ) ⋆ (pshare p q' (p.off.toNat + n) (some (γ, e)) ⋆
        FAssn.ex fun tl : Array Byte => ⟪tl.size = n - len⟫ ⋆ (up (regionIn (p.add (len : Int)) A (L.buf v).S K 1 tl) ⋆
          pclaim p (p.off.toNat + len) (p.off.toNat + n) (some (γ, e)))))) := by
  have hb := hpc.trans hvc.symm
  obtain ⟨ej, hej⟩ : ∃ ej, ej = ei + (n - len) := ⟨_, rfl⟩
  rw [← hej] at hcap ⊢
  replace hej : (L.buf v).ptr.off.toNat + ej = p.off.toNat + n := by omega
  refine bumps_elim_grant fun w hw hM => ?_
  have hg := hw.grants _ _ hM
  obtain ⟨rfl, hK⟩ := hw.labels hg hb
  obtain ⟨b, hpb, hp0, -⟩ := hw.grant hM
  have hv := (hw.ok v (List.mem_cons_self ..)).1
  have h0 := hv.off
  have hsz := (hw.head v rfl).2
  let tl := w.tail.extract 0 (n - len)
  let rest := w.tail.extract (n - len) w.tail.size
  have ep : (L.buf v).ptr.add (ei : Int) = p.add (len : Int) := ptr_eq hb.symm (by simp only [Ptr.add]; omega)
  have ew : (p.add (len : Int)).add ((n - len : Nat) : Int) = (L.buf v).ptr.add (ej : Int) :=
    ptr_eq hb (by simp only [Ptr.add]; omega)
  let F := pclaim (L.buf v).ptr ((L.buf v).ptr.off.toNat + ei) (L.buf v).fin (some (γ, e)) ⋆ (JunkAt w.jh ⋆ restOf L t v vs γ e w.pool)
  refine EUpd.trans (EUpd.of_imp (P' := (gauthP γ e w.M t ⋆ (gfrag γ e i (p, len, q, (L.buf v).A, K, φ) ⋆
      (pshare p q' (p.off.toNat + len) (some (γ, e)) ⋆ (LedgerRcpts γ e w.M ⋆ pshare (L.buf v).ptr w.q (L.buf v).fin t)))) ⋆
      (up (regionIn (p.add (len : Int)) (L.buf v).A (L.buf v).S (L.buf v).K 1 tl) ⋆
        (up (regionIn ((L.buf v).ptr.add (ej : Int)) (L.buf v).A (L.buf v).S (L.buf v).K 1 rest) ⋆ F))) fun _ h => ?_) ?_
  · have h := sep_mono_left (Q := up (regionIn ((L.buf v).ptr.add (ei : Int)) (L.buf v).A (L.buf v).S (L.buf v).K 1 tl) ⋆
        up (regionIn (((L.buf v).ptr.add (ei : Int)).add ((n - len : Nat) : Int)) (L.buf v).A (L.buf v).S (L.buf v).K 1 rest))
      (fun _ x => up_regionIn_split (k := n - len) (a' := 1) (by omega) (Nat.mod_one _) x)
      (of_eq (Q := up (regionIn ((L.buf v).ptr.add (ei : Int)) (L.buf v).A (L.buf v).S (L.buf v).K 1 w.tail) ⋆ ((gauthP γ e w.M t ⋆
        (gfrag γ e i (p, len, q, (L.buf v).A, K, φ) ⋆ (pshare p q' (p.off.toNat + len) (some (γ, e)) ⋆
          (LedgerRcpts γ e w.M ⋆ pshare (L.buf v).ptr w.q (L.buf v).fin t)))) ⋆ F)) (by simp only [parts_cons, F]; ac_rfl) h)
    rw [ep, ew] at h
    exact of_eq (by ac_rfl) h
  refine EUpd.trans (EUpd.frame (ledger_regrow (K' := K) (n' := n) hq hb (by unfold BumpBuf.fin; omega)))
    (EUpd.trans (EUpd.frameL (relabel (S' := (L.buf v).S) (K' := K) hK)) (EUpd.of_imp fun _ h => ?_))
  let g : GRegion := (p, n, q, (L.buf v).A, K, φ)
  let w' : BumpV := ⟨rest, w.q, w.pool, w.mN, w.M.set i (some g), w.jh⟩
  have hw' : BumpFacts L (v :: vs) ej w' := hw.step (i := i) (x := some g) rfl (Nat.le_refl _) (hw.lt hM)
    hcap (by simp only [w', rest, Array.size_extract]; omega)
    (fun _ h => by cases h; exact hg.repoint (List.mem_cons_self ..) hb (by unfold BumpBuf.fin; omega)) (fun _ h => h)
    (fun _ _ h => .inl h)
    (fun c y h => by rw [hM] at h; exact .inr (.inl ⟨h.1, h.2.1, by have := h.2.2; omega⟩))
    (fun y h1 h2 => .inr ⟨hb.trans hv.blk, by omega, by omega⟩) (acct_same hM rfl rfl) (fun _ h => h)
  have hcl : pclaim (L.buf v).ptr ((L.buf v).ptr.off.toNat + ei) (L.buf v).fin (some (γ, e)) =
      (pclaim p (p.off.toNat + len) (p.off.toNat + n) (some (γ, e)) ⋆
        pclaim (L.buf v).ptr ((L.buf v).ptr.off.toNat + ej) (L.buf v).fin (some (γ, e))) := by
    rw [pclaim_rebase hb, ← hlast, ← hej, pclaim_split (by omega) (by unfold BumpBuf.fin; omega)]
  refine bumps_intro hw' (of_eq (Q := ((gauthP γ e w'.M t ⋆ LedgerRcpts γ e w'.M) ⋆ w'.parts L t γ e ej (v :: vs)) ⋆
    (gfrag γ e i g ⋆ (pshare p q' (p.off.toNat + n) (some (γ, e)) ⋆ FAssn.ex fun tl : Array Byte =>
      ⟪tl.size = n - len⟫ ⋆ (up (regionIn (p.add (len : Int)) (L.buf v).A (L.buf v).S K 1 tl) ⋆
        pclaim p (p.off.toNat + len) (p.off.toNat + n) (some (γ, e)))))) rfl ?_)
  have h := of_eq (Q := (up (regionIn (p.add (len : Int)) (L.buf v).A (L.buf v).S K 1 tl) ⋆
      pclaim p (p.off.toNat + len) (p.off.toNat + n) (some (γ, e))) ⋆
    (((gauthP γ e w'.M t ⋆ LedgerRcpts γ e w'.M) ⋆ w'.parts L t γ e ej (v :: vs)) ⋆
      (gfrag γ e i g ⋆ pshare p q' (p.off.toNat + n) (some (γ, e)))))
    (by simp only [parts_cons, F, hcl, w', g]; ac_rfl) h
  exact of_eq (by ac_rfl) (sep_mono_left (Q := FAssn.ex fun tl : Array Byte => ⟪tl.size = n - len⟫ ⋆
    (up (regionIn (p.add (len : Int)) (L.buf v).A (L.buf v).S K 1 tl) ⋆ pclaim p (p.off.toNat + len) (p.off.toNat + n) (some (γ, e))))
    (fun _ x => ⟨tl, sep_lift.mpr ⟨by simp only [tl, Array.size_extract]; omega, x⟩⟩) h)

/-! ## The head's region grows in place

The owner of the regions may ask its world to enlarge the head's region while grants of it are out:
the request takes the share that the allocator keeps of the region's block, and no bytes. So the state
opens into that share and the rest (`bumps_lent`), and closes over the larger region (`bumps_grow_node`). -/

/-- The state with the regions `v :: vs` without the share `q` of the head's block that it keeps. -/
def bumpsLent (L : BumpLayout V) (t : STag) (v : V) (vs : List V) (γ e ei : Nat) (q : Frac) : FAssn :=
  FAssn.ex fun w : BumpV => ⟪BumpFacts L (v :: vs) ei w ∧ w.q = q⟫ ⋆ ((gauthP γ e w.M t ⋆ LedgerRcpts γ e w.M) ⋆
    (up (regionIn ((L.buf v).ptr.add (ei : Int)) (L.buf v).A (L.buf v).S (L.buf v).K 1 w.tail) ⋆ (JunkAt w.jh ⋆
      (pclaim (L.buf v).ptr ((L.buf v).ptr.off.toNat + ei) (L.buf v).fin (some (γ, e)) ⋆ restOf L t v vs γ e w.pool))))

/-- **The head's kept share** next to the rest of the state: at most the share that came with the region. -/
theorem bumps_lent : bumps L t (v :: vs) γ e ei = FAssn.ex fun q => ⟪q.val ≤ (L.q v).val⟫ ⋆
    (pshare (L.buf v).ptr q (L.buf v).fin t ⋆ bumpsLent L t v vs γ e ei q) := by
  funext r
  refine propext ⟨fun ⟨w, h⟩ => ?_, fun ⟨q, h⟩ => ?_⟩
  · obtain ⟨hw, h⟩ := sep_lift.mp h
    refine ⟨w.q, sep_lift.mpr ⟨hw.share v rfl, ?_⟩⟩
    exact sep_mono_right (fun _ x => ⟨w, sep_lift.mpr ⟨⟨hw, rfl⟩, x⟩⟩)
      (of_eq (by simp only [parts_cons]; ac_rfl) h)
  · obtain ⟨w, h⟩ := sep_exR (sep_lift.mp h).2
    obtain ⟨⟨hw, rfl⟩, h⟩ := sep_lift.mp (of_eq (sep_left_comm_eq _ _ _) h)
    exact ⟨w, sep_lift.mpr ⟨hw, of_eq (by simp only [parts_cons]; ac_rfl) h⟩⟩

/-- **The head's region has grown** from the node `v`'s to the node `v'`'s: the same start and labels (a
kind of the same normal form), the new bytes join the tail, their claim is lent as the ledger's
(`EUpd.plendC`), and the kept share is at the region's new end. The grants stay as they are. -/
theorem bumps_grow_node {v' : V} {q : Frac} (hp : (L.buf v').ptr = (L.buf v).ptr) (hA : (L.buf v').A = (L.buf v).A)
    (hK : (L.buf v').K.norm = (L.buf v).K.norm) (hc : (L.buf v).cap ≤ (L.buf v').cap) (hq : L.q v' = L.q v)
    (hv : (L.buf v').Ok) :
    EUpd (bumpsLent L t v vs γ e ei q ⋆ (pshare (L.buf v).ptr q (L.buf v').fin t ⋆
        FAssn.ex fun bs : Array Byte => ⟪bs.size = (L.buf v').cap - (L.buf v).cap⟫ ⋆
          (up (regionIn ((L.buf v).ptr.add ((L.buf v).cap : Int)) (L.buf v).A (L.buf v').S (L.buf v').K 1 bs) ⋆
            pclaim (L.buf v).ptr (L.buf v).fin (L.buf v').fin t)))
      (bumps L t (v' :: vs) γ e ei) := by
  refine EUpd.ex fun w => EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h) (EUpd.lift fun ⟨hw, hqw⟩ => ?_)
  subst hqw
  rw [← sep_assoc_eq]
  refine EUpd.trans (EUpd.of_imp fun _ h => sep_ex.mp (sep_comm h)) (EUpd.exAll fun bs =>
    EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h) (EUpd.lift fun hbs => ?_))
  have h0 := (hw.ok v (List.mem_cons_self ..)).1.off
  obtain ⟨hle, hsz⟩ := hw.head v rfl
  have hblk : (L.buf v').blk = (L.buf v).blk := by unfold BumpBuf.blk; rw [hp]
  have hf : (L.buf v).fin ≤ (L.buf v').fin := by unfold BumpBuf.fin; rw [hp]; omega
  have hef : (L.buf v).ptr.off.toNat + ei ≤ (L.buf v).fin := by unfold BumpBuf.fin; omega
  let F := JunkAt w.jh ⋆ (pclaim (L.buf v).ptr ((L.buf v).ptr.off.toNat + ei) (L.buf v).fin (some (γ, e)) ⋆
    (restOf L t v vs γ e w.pool ⋆ (pshare (L.buf v).ptr w.q (L.buf v').fin t ⋆ LedgerRcpts γ e w.M)))
  let NB := up (regionIn ((L.buf v).ptr.add ((L.buf v).cap : Int)) (L.buf v).A (L.buf v').S (L.buf v').K 1 bs)
  refine EUpd.trans (EUpd.of_ac (Q := (gauthP γ e w.M t ⋆ pclaim (L.buf v).ptr (L.buf v).fin (L.buf v').fin t) ⋆
      (up (regionIn ((L.buf v).ptr.add (ei : Int)) (L.buf v).A (L.buf v).S (L.buf v).K 1 w.tail) ⋆ (NB ⋆ F)))
    (by simp only [F, NB]; ac_rfl)) ?_
  refine EUpd.trans (EUpd.frame EUpd.plendC) (EUpd.trans (EUpd.frameL (relabel (S' := (L.buf v').S) hK))
    (EUpd.of_imp fun _ h => ?_))
  -- the new bytes join the tail
  have ew : (L.buf v).ptr.add ((L.buf v).cap : Int) = ((L.buf v).ptr.add (ei : Int)).add (w.tail.size : Int) :=
    ptr_eq rfl (by simp only [Ptr.add]; omega)
  have h := sep_mono_left (Q := up (regionIn ((L.buf v).ptr.add (ei : Int)) (L.buf v).A (L.buf v').S (L.buf v').K 1 (w.tail ++ bs)))
    (fun _ x => up_regionIn_join ew x)
    (of_eq (Q := (up (regionIn ((L.buf v).ptr.add (ei : Int)) (L.buf v).A (L.buf v').S (L.buf v').K 1 w.tail) ⋆ NB) ⋆
      ((gauthP γ e w.M t ⋆ (pclaim (L.buf v).ptr (L.buf v).fin (L.buf v').fin (some (γ, e)) ⋆
        pcrcpt (L.buf v).ptr (L.buf v).fin (L.buf v').fin γ e)) ⋆ F)) (by ac_rfl) h)
  let w' : BumpV := ⟨w.tail ++ bs, w.q, w.pool, w.mN, w.M, w.jh⟩
  have hav : ∀ b x, w.Avail L (v :: vs) ei b x → w'.Avail L (v' :: vs) ei b x := fun b x h => by
    rcases h with h | h | ⟨u, hu, hb, h1, h2⟩
    · exact .inl h
    · exact .inr (.inl h)
    · cases hu; exact .inr (.inr ⟨v', rfl, hp ▸ hb, by rw [hp]; exact h1, Nat.lt_of_lt_of_le h2 hf⟩)
  -- the grown list's nodes are the old list's, with the same start and labels
  have back : ∀ u ∈ v' :: vs, ∃ u0 ∈ v :: vs, (L.buf u).ptr = (L.buf u0).ptr ∧ (L.buf u).A = (L.buf u0).A ∧
      (L.buf u).K.norm = (L.buf u0).K.norm := fun u hu => by
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨v, List.mem_cons_self .., hp, hA, hK⟩
    · exact ⟨u, List.mem_cons_of_mem _ hu, rfl, rfl, rfl⟩
  have fwd : ∀ u ∈ v :: vs, ∃ u' ∈ v' :: vs, (L.buf u').ptr = (L.buf u).ptr ∧ (L.buf u').A = (L.buf u).A ∧
      (L.buf u').K.norm = (L.buf u).K.norm ∧ (L.buf u).fin ≤ (L.buf u').fin := fun u hu => by
    rcases List.mem_cons.mp hu with rfl | hu
    · exact ⟨v', List.mem_cons_self .., hp, hA, hK, hf⟩
    · exact ⟨u, List.mem_cons_of_mem _ hu, rfl, rfl, rfl, Nat.le_refl _⟩
  have hw' : BumpFacts L (v' :: vs) ei w' := {
    ok := fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨hv, hq ▸ (hw.ok v (List.mem_cons_self ..)).2⟩
      · exact hw.ok u (List.mem_cons_of_mem _ hu)
    agree := fun u hu u' hu' hb => by
      obtain ⟨u0, h1, e1, e2, e3⟩ := back u hu
      obtain ⟨u1, h2, e4, e5, e6⟩ := back u' hu'
      rw [e1, e4] at hb
      rw [e2, e3, e5, e6]; exact hw.agree u0 h1 u1 h2 hb
    head := fun u hu => by
      cases hu; exact ⟨Nat.le_trans hle hc, by simp only [w', Array.size_append]; omega⟩
    fresh := hw.fresh
    grants := fun i g hg => by
      obtain ⟨p, n, q, A, K, φ⟩ := g
      obtain ⟨⟨u, hu, hb, h1, h2, h3⟩, u', hu', hb', h4⟩ := hw.grants i _ hg
      obtain ⟨x, hx, e1, e2, e3, -⟩ := fwd u hu
      obtain ⟨y, hy, e4, -, -, e5⟩ := fwd u' hu'
      exact ⟨⟨x, hx, by rw [e1]; exact hb, by rw [e2]; exact h1, by rw [e3]; exact h2, by rw [e1]; exact h3⟩,
        y, hy, by rw [e4]; exact hb', Nat.le_trans h4 e5⟩
    cov := fun u hu x h1 h2 => by
      rcases List.mem_cons.mp hu with rfl | hu
      · rw [hblk]; rw [hp] at h1
        by_cases hx : x < (L.buf v).fin
        · exact hav _ _ (hw.cov v (List.mem_cons_self ..) x h1 hx)
        · exact .inr (.inr ⟨u, rfl, by rw [hp]; exact (hw.ok v (List.mem_cons_self ..)).1.blk, by rw [hp]; omega, h2⟩)
      · exact hav _ _ (hw.cov u (List.mem_cons_of_mem _ hu) x h1 h2)
    lab := fun u hu x c hx => by
      obtain ⟨u0, h1, e1, e2, e3⟩ := back u hu
      have eb : (L.buf u).blk = (L.buf u0).blk := by unfold BumpBuf.blk; rw [e1]
      rw [eb] at hx; rw [e2, e3]; exact hw.lab u0 h1 x c hx
    acct := fun b => by
      have := hw.acct b
      simp only [w', BumpV.kept, sumOn, List.map_cons, BumpLayout.lent, hblk, hq] at this ⊢
      exact this
    reach := hw.reach
    share := fun u hu => by cases hu; rw [hq]; exact hw.share v rfl }
  refine ⟨w', sep_lift.mpr ⟨hw', of_eq ?_ h⟩⟩
  have hcl : pclaim (L.buf v).ptr ((L.buf v).ptr.off.toNat + ei) (L.buf v').fin (some (γ, e)) =
      (pclaim (L.buf v).ptr ((L.buf v).ptr.off.toNat + ei) (L.buf v).fin (some (γ, e)) ⋆
        pclaim (L.buf v).ptr (L.buf v).fin (L.buf v').fin (some (γ, e))) := (pclaim_split hef hf).symm
  have hrc : pcrcpt (L.buf v).ptr (L.buf v).ptr.off.toNat (L.buf v').fin γ e =
      (pcrcpt (L.buf v).ptr (L.buf v).ptr.off.toNat (L.buf v).fin γ e ⋆
        pcrcpt (L.buf v).ptr (L.buf v).fin (L.buf v').fin γ e) := (pcrcpt_split (by omega) hf).symm
  simp only [parts_cons, restOf, hp, hA, hblk, hcl, hrc, F, w']
  ac_rfl

/-! ## Regions join the list, and the whole list goes back -/

/-- A region whole: its bytes, its claim in the world `t` and the share that came with it. -/
def BumpLayout.whole (L : BumpLayout V) (t : STag) (v : V) : FAssn :=
  known (L.buf v).blk (L.buf v).A ⋆ ((FAssn.ex fun bs : Array Byte => ⟪bs.size = (L.buf v).cap⟫ ⋆
    up (regionIn (L.buf v).ptr (L.buf v).A (L.buf v).S (L.buf v).K 1 bs)) ⋆
      (pclaim (L.buf v).ptr (L.buf v).ptr.off.toNat (L.buf v).fin t ⋆ pshare (L.buf v).ptr (L.q v) (L.buf v).fin t))

/-- The nodes `vs`, each whole with its memory. -/
def BumpLayout.wholes (L : BumpLayout V) (t : STag) : List V → FAssn
  | [] => emp
  | v :: vs => (L.whole t v ⋆ L.mem v vs) ⋆ L.wholes t vs

/-- The junk's bytes in the regions' blocks have the regions' labels. -/
def BumpLayout.Labels (L : BumpLayout V) (vs : List V) (jh : Heap) : Prop :=
  ∀ v ∈ vs, ∀ x c, jh ((L.buf v).blk, x) = some c → c.addr = (L.buf v).A ∧ c.kind.norm = (L.buf v).K.norm

/-- **The head is sealed**: its tail becomes junk, its tail claim is forgotten, its kept share joins the
pool. -/
private theorem seal_head {w : BumpV} (hw : BumpFacts L vs ei w) :
    EUpd (w.parts L t γ e ei vs ⋆ L.headMem vs)
      (FAssn.ex fun jh => ⟪(∀ l, w.jh l ≠ none → jh l ≠ none) ∧
          (∀ u ∈ vs.head?, ∀ x, (L.buf u).ptr.off.toNat + ei ≤ x → x < (L.buf u).fin → jh ((L.buf u).blk, x) ≠ none) ∧
          (∀ l c, jh l = some c → w.jh l = some c ∨ ∃ u ∈ vs, (L.buf u).ptr.block = some l.1 ∧ c.addr = (L.buf u).A ∧
            c.kind.norm = (L.buf u).K.norm)⟫ ⋆
        (L.sealed γ e vs ⋆ (sharesL t (w.kept L vs) ⋆ JunkAt jh))) := by
  cases vs with
  | nil =>
    exact EUpd.of_imp fun _ h => ⟨w.jh, sep_lift.mpr ⟨⟨fun _ h => h, fun _ h => (nomatch h), fun _ _ h => .inl h⟩,
      of_eq (by simp only [BumpV.parts, BumpV.headParts, BumpLayout.headMem, BumpLayout.sealed, BumpV.kept,
        List.tail_nil, Zig.sep_emp_eq, Zig.emp_sep_eq]) h⟩⟩
  | cons v vs =>
    have hv := (hw.ok v (List.mem_cons_self ..)).1
    have hh := hw.head v rfl
    refine EUpd.trans (EUpd.of_ac (Q := pclaim (L.buf v).ptr ((L.buf v).ptr.off.toNat + ei) (L.buf v).fin (some (γ, e)) ⋆
      ((up (regionIn ((L.buf v).ptr.add (ei : Int)) (L.buf v).A (L.buf v).S (L.buf v).K 1 w.tail) ⋆ JunkAt w.jh) ⋆ (pshare (L.buf v).ptr w.q (L.buf v).fin t ⋆
        (restOf L t v vs γ e w.pool ⋆ L.mem v vs)))) (by simp only [parts_cons, BumpLayout.headMem]; ac_rfl))
      (EUpd.trans pclaim_drop (EUpd.trans (junk_give (p := (L.buf v).ptr) (lo := ei) hv.off rfl rfl)
        (EUpd.exAll fun jh => EUpd.lift fun ⟨hg, hf⟩ => EUpd.of_imp fun _ h => ⟨jh, sep_lift.mpr ⟨⟨hg.1, ?_, ?_⟩, ?_⟩⟩)))
    · intro u hu x h1 h2
      cases hu
      exact hg.2 _ _ hv.blk h1 (by unfold BumpBuf.fin at h2; omega)
    · exact fun l c h => (hf l c h).imp_right fun h => ⟨v, List.mem_cons_self .., h.1, h.2.1, by rw [h.2.2]⟩
    · have hs : pshare (L.buf v).ptr w.q (L.buf v).fin t = bshare (L.buf v).blk w.q (L.buf v).fin t :=
        funext fun _ => propext (pshare_iff hv.blk)
      exact of_eq (by simp only [restOf, BumpLayout.sealed, BumpV.kept, sharesL, hs]; ac_rfl) h

/-- **A region joins the list**, when its labels agree with the regions and the junk of its block. -/
private theorem push_core {w : BumpV} (hw : BumpFacts L vs ei w) (hv : (L.buf v).Ok) (hq : 0 < (L.q v).val)
    (hag : ∀ u ∈ vs, (L.buf u).ptr.block = (L.buf v).ptr.block → (L.buf u).A = (L.buf v).A ∧ (L.buf u).K.norm = (L.buf v).K.norm)
    (hlab : ∀ x c, w.jh ((L.buf v).blk, x) = some c → c.addr = (L.buf v).A ∧ c.kind.norm = (L.buf v).K.norm) :
    EUpd (((gauthP γ e w.M t ⋆ LedgerRcpts γ e w.M) ⋆ w.parts L t γ e ei vs) ⋆ (L.headMem vs ⋆ L.whole t v))
      (bumps L t (v :: vs) γ e 0) := by
  have h0 := hv.off
  refine EUpd.trans (EUpd.of_ac (Q := (w.parts L t γ e ei vs ⋆ L.headMem vs) ⋆
    ((gauthP γ e w.M t ⋆ LedgerRcpts γ e w.M) ⋆ L.whole t v)) (by ac_rfl)) (EUpd.trans (EUpd.frame (seal_head hw)) ?_)
  refine EUpd.trans (EUpd.of_imp fun _ h => sep_ex.mp h) (EUpd.exAll fun jh => ?_)
  refine EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h) (EUpd.lift fun ⟨hj1, hj2, hj3⟩ => ?_)
  let bytes := FAssn.ex fun bs : Array Byte => ⟪bs.size = (L.buf v).cap⟫ ⋆ up (regionIn (L.buf v).ptr (L.buf v).A (L.buf v).S (L.buf v).K 1 bs)
  let F := known (L.buf v).blk (L.buf v).A ⋆ (pshare (L.buf v).ptr (L.q v) (L.buf v).fin t ⋆ (LedgerRcpts γ e w.M ⋆
    (L.sealed γ e vs ⋆ (sharesL t (w.kept L vs) ⋆ JunkAt jh))))
  refine EUpd.trans (EUpd.of_ac (Q := (gauthP γ e w.M t ⋆ pclaim (L.buf v).ptr (L.buf v).ptr.off.toNat (L.buf v).fin t) ⋆ (bytes ⋆ F))
    (by simp only [BumpLayout.whole, F, bytes]; ac_rfl)) (EUpd.trans (EUpd.frame EUpd.plendC)
      (EUpd.of_imp fun _ h => ?_))
  have h := of_eq (Q := bytes ⋆ ((gauthP γ e w.M t ⋆ (pclaim (L.buf v).ptr (L.buf v).ptr.off.toNat (L.buf v).fin (some (γ, e)) ⋆
    pcrcpt (L.buf v).ptr (L.buf v).ptr.off.toNat (L.buf v).fin γ e)) ⋆ F)) (by ac_rfl) h
  obtain ⟨bs, h⟩ := sep_ex.mp h
  obtain ⟨hbs, h⟩ := sep_lift.mp (sep_assoc h)
  let w' : BumpV := ⟨bs, L.q v, w.kept L vs, w.mN, w.M, jh⟩
  have hw' : BumpFacts L (v :: vs) 0 w' := {
    ok := fun u hu => by rcases List.mem_cons.mp hu with rfl | hu; exact ⟨hv, hq⟩; exact hw.ok u hu
    agree := fun u hu u' hu' hb => by
      rcases List.mem_cons.mp hu with rfl | h1 <;> rcases List.mem_cons.mp hu' with rfl | h2
      · exact ⟨rfl, rfl⟩
      · have := hag u' h2 hb.symm; exact ⟨this.1.symm, this.2.symm⟩
      · exact hag u h1 hb
      · exact hw.agree u h1 u' h2 hb
    head := fun u hu => by cases hu; exact ⟨Nat.zero_le _, hbs⟩
    fresh := hw.fresh
    grants := fun i g hg => by
      obtain ⟨p, n, q, A, K, φ⟩ := g
      obtain ⟨⟨u, hu, h1⟩, u', hu', h2⟩ := hw.grants i _ hg
      exact ⟨⟨u, List.mem_cons_of_mem _ hu, h1⟩, u', List.mem_cons_of_mem _ hu', h2⟩
    cov := fun u hu x h1 h2 => by
      rcases List.mem_cons.mp hu with rfl | hu
      · exact .inr (.inr ⟨u, rfl, hv.blk, by omega, h2⟩)
      · rcases hw.cov u hu x h1 h2 with h | h | ⟨u', hu', hb, h3, h4⟩
        · exact .inl (hj1 _ h)
        · exact .inr (.inl h)
        · refine .inl ?_
          have e : (L.buf u').blk = (L.buf u).blk :=
            Option.some.inj ((hw.ok u' (List.mem_of_mem_head? hu')).1.blk.symm.trans hb)
          exact e ▸ hj2 u' hu' x h3 h4
    lab := fun u hu x c hc => by
      rcases hj3 _ c hc with hc' | ⟨u', hu', hb, hA, hK⟩
      · rcases List.mem_cons.mp hu with rfl | hu
        · exact hlab x c hc'
        · exact hw.lab u hu x c hc'
      · rcases List.mem_cons.mp hu with rfl | hu
        · have := hag u' hu' (hb.trans hv.blk.symm); exact ⟨hA.trans this.1, hK.trans this.2⟩
        · have := hw.agree u' hu' u hu (hb.trans (hw.ok u hu).1.blk.symm)
          exact ⟨hA.trans this.1, hK.trans this.2⟩
    acct := fun b => by
      have := hw.acct b
      simp only [w', BumpV.kept, sumOn, List.map_cons, BumpLayout.lent] at this ⊢
      grind
    reach := fun u hu => by
      cases vs with
      | nil => cases hu
      | cons u' vs =>
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨_, List.mem_cons_self ..⟩
        · obtain ⟨q, hq⟩ := hw.reach u hu; exact ⟨q, List.mem_cons_of_mem _ hq⟩
    share := fun u hu => by cases hu; exact Rat.le_refl }
  have e0 : (L.buf v).ptr.add ((0 : Nat) : Int) = (L.buf v).ptr := by simp [Ptr.add]
  exact ⟨w', sep_lift.mpr ⟨hw', of_eq (by simp only [parts_cons, restOf, F, w', e0, Nat.add_zero]; ac_rfl) h⟩⟩

/-- **The first region** of a ledger with no grant and no region, with junk of its labels. -/
theorem bumps_first {jh : Heap} (hv : (L.buf v).Ok) (hq : 0 < (L.q v).val) (hlab : L.Labels [v] jh) :
    EUpd ((gauthP γ e GMap.empty t ⋆ LedgerRcpts γ e GMap.empty) ⋆ (JunkAt jh ⋆ L.whole t v))
      (bumps L t [v] γ e 0) :=
  EUpd.trans (EUpd.of_ac (by
    simp only [BumpV.parts, BumpV.headParts, BumpLayout.headMem, BumpLayout.sealed, sharesL, List.tail_nil,
      Zig.emp_sep_eq]; ac_rfl))
    (push_core (vs := []) (ei := 0) (w := ⟨#[], Frac.one, [], 0, GMap.empty, jh⟩) (empty_facts jh) hv hq
      (fun _ h => by cases h) (fun x c h => hlab v (List.mem_cons_self ..) x c h))

/-- **A ledger with no grant is an allocator with no region**, whatever junk it has. -/
theorem bumps_nil {jh : Heap} :
    EUpd ((gauthP γ e GMap.empty t ⋆ LedgerRcpts γ e GMap.empty) ⋆ JunkAt jh) (bumps L t [] γ e 0) :=
  EUpd.of_imp fun _ h => ⟨⟨#[], Frac.one, [], 0, GMap.empty, jh⟩, sep_lift.mpr ⟨empty_facts jh, of_eq (by
    simp only [BumpV.parts, BumpV.headParts, BumpLayout.sealed, sharesL, List.tail_nil,
      Zig.emp_sep_eq]) h⟩⟩

/-- **A ledger with no grant** at epoch `e` and the junk of its past ones: what is left of a state that has
given back every region. -/
@[fsym_atom] def noGrants (t : STag) (γ e : Nat) : FAssn :=
  (gauthP γ e GMap.empty t ⋆ LedgerRcpts γ e GMap.empty) ⋆ Junk

/-- **Nobody holds a grant of a ledger with no grant**: a grant's token names a grant of the ledger's map. -/
theorem noGrants_gfrag_false {i : Nat} {g : GRegion} {X : FAssn} {m : Mem} {r rF : Res} (hh : Holds m r rF) (hs : m.FSeq)
    (h : (noGrants t γ e ⋆ (gfrag γ e i g ⋆ X)) r) : False := by
  have hi := ledger_grant_fact (M := GMap.empty) (t := t) (i := i) (g := g)
    (X := X ⋆ (LedgerRcpts γ e GMap.empty ⋆ Junk)) m r rF hh (of_eq (by simp only [noGrants]; ac_rfl) h) hs
  cases hi

/-- `bumps_nil` from the ledger with no grant. -/
theorem bumps_restart : EUpd (noGrants t γ e) (bumps L t [] γ e 0) :=
  EUpd.trans (EUpd.of_imp fun _ h => sep_ex.mp (sep_comm h)) <| EUpd.exAll fun _ =>
    EUpd.trans (EUpd.of_imp fun _ h => sep_comm h) bumps_nil

/-- **A new ledger with no region**, at epoch `0`, whose whole epoch token is the owner's. -/
theorem ledger_new {P : FAssn} :
    EUpd P (FAssn.ex fun γ => ((gauthP γ 0 GMap.empty t ⋆ LedgerRcpts γ 0 GMap.empty) ⋆
      JunkAt (fun _ => none)) ⋆ (epTok γ 0 Frac.one ⋆ P)) :=
  EUpd.trans (EUpd.trans (EUpd.of_imp fun _ h => sep_comm (sep_emp.mpr h))
    (EUpd.of_upd (Upd.frame (R := P) (Upd.alloc t)))) (EUpd.ex fun γ => EUpd.of_imp fun _ h => ⟨γ, by
      have h := sep_mono_right (Q := FAssn.emp) (R := JunkAt (fun _ => none))
        (fun _ x => ⟨by rw [x.1]; rfl, x.2.1, x.2.2⟩) (sep_emp.mpr h)
      exact of_eq (by simp only [ledgerRcpts_empty, Zig.sep_emp_eq]; ac_rfl) h⟩)

/-- A cell of the junk is owned, with its labels. -/
private theorem junkAt_owns {jh : Heap} {b x : Nat} {c : Cell} (h : jh (b, x) = some c) :
    Owns b x c.addr c.kind (JunkAt jh) := by
  rintro r ⟨he, -⟩
  have := congrFun he (b, x)
  simp only [FHeap.erase, h] at this
  cases e : r.heap (b, x) with
  | none => rw [e] at this; cases this
  | some fc =>
    rw [e] at this
    simp only [Option.map_some, Option.some.injEq] at this
    exact ⟨fc, rfl, by rw [this], by rw [this]⟩

/-- **An owned byte tells its block's address.** -/
theorem known_of_owns {b x A : Nat} {K : BlockKind} {P : FAssn} (h : Owns b x A K P) : EUpd P (known b A ⋆ P) := by
  intro m r rF hh hp _
  have hkn : m.kn (.addr b A) := by
    obtain ⟨blk, hblk, -, -, -, ha, -⟩ := h.block hh hp
    exact ⟨blk, hblk, ha⟩
  exact ⟨⟨r.heap, r.know.union (Know.single (.addr b A)), r.gh⟩, Holds.addKnow (Know.sub_single hkn) hh,
    sep_comm ⟨r, ⟨FHeap.empty, Know.single (.addr b A), Ghost.unit⟩, FHeap.disjoint_empty _,
      by rw [FHeap.union_empty, Ghost.add_unit], hp, rfl, rfl, rfl⟩⟩

/-- Two owned bytes of one block have the same labels. -/
private theorem owns_agree {b x y A A' : Nat} {K K' : BlockKind} {P : FAssn} (h : Owns b x A K P)
    (h' : Owns b y A' K' P) {m : Mem} {r rF : Res} (hh : Holds m r rF) (hp : P r) : A = A' ∧ K.norm = K'.norm := by
  obtain ⟨_, e1, -, -, -, a1, k1⟩ := h.block hh hp
  obtain ⟨_, e2, -, -, -, a2, k2⟩ := h'.block hh hp
  rw [e1] at e2; cases e2
  exact ⟨a1.symm.trans a2, k1.symm.trans k2⟩

/-- The link word of a node owns a byte of its region's block, with the region's labels. -/
private theorem link_owns (hl : L.Linked) {b : BlockId} (hb : (L.buf v).ptr.block = some b) :
    Owns b ((L.link v).off.toNat + 0) (L.buf v).A (L.buf v).K (L.linkAt v vs) :=
  have hs : (Enc.encode (vs.head?.map L.node)).size = 8 := LawfulEnc.size_encode _
  Owns.region ((hl.blk v).trans hb) (by omega)

private theorem sealed_owns (hl : L.Linked) {b : BlockId} {u : V} (hb : (L.buf u).ptr.block = some b) :
    ∀ {vs : List V}, u ∈ vs → Owns b ((L.link u).off.toNat + 0) (L.buf u).A (L.buf u).K (L.sealed γ e vs)
  | [], h => absurd h List.not_mem_nil
  | v :: vs, h => by
    rcases List.mem_cons.mp h with rfl | h
    · refine Owns.within (link_owns (vs := vs) hl hb) ?_
      simp only [BumpLayout.sealed, BumpLayout.mem, hl.on, ite_true]
      exact Within.sepL (Within.sepR (Within.sepR (Within.sepR (Within.refl _))))
    · exact Owns.within (sealed_owns hl hb h) (Within.sepR (Within.refl _))

/-- **A region whole joins the list** as its head, next to its owned link word: the old head is sealed
(its tail becomes junk), the region's claim is lent as the ledger's. The labels of one block agree
because the allocator owns a byte of each region's block. -/
theorem bumps_push [hl : L.Linked] (hv : (L.buf v).Ok) (hq : 0 < (L.q v).val) :
    EUpd (bumps L t vs γ e ei ⋆ (L.headMem vs ⋆ (L.whole t v ⋆ L.linkAt v vs)))
      (bumps L t (v :: vs) γ e 0 ⋆ L.linkAt v vs) := by
  refine bumps_elim fun w hw => ?_
  refine EUpd.withFact (φ := (∀ u ∈ vs, (L.buf u).ptr.block = (L.buf v).ptr.block → (L.buf u).A = (L.buf v).A ∧ (L.buf u).K.norm = (L.buf v).K.norm) ∧
    (∀ x c, w.jh ((L.buf v).blk, x) = some c → c.addr = (L.buf v).A ∧ c.kind.norm = (L.buf v).K.norm)) (fun m r rF hh hp _ => ?_)
    fun ⟨hag, hlab⟩ => EUpd.trans (EUpd.of_ac (by ac_rfl)) (EUpd.frame (push_core hw hv hq hag hlab))
  have hv' : Owns _ _ _ _ (((gauthP γ e w.M t ⋆ LedgerRcpts γ e w.M) ⋆ w.parts L t γ e ei vs) ⋆
      (L.headMem vs ⋆ (L.whole t v ⋆ L.linkAt v vs))) :=
    Owns.within (link_owns (vs := vs) hl hv.blk) (Within.sepR (Within.sepR (Within.sepR (Within.refl _))))
  refine ⟨fun u hu hb => ?_, fun x c hc => owns_agree
    (Owns.within (junkAt_owns hc) (Within.sepL (Within.sepR (Within.sepR (Within.sepR (Within.sepR
      (Within.refl _))))))) hv' hh hp⟩
  have hb' := hb.trans hv.blk
  suffices h : Owns _ ((L.link u).off.toNat + 0) _ _ (((gauthP γ e w.M t ⋆ LedgerRcpts γ e w.M) ⋆
      w.parts L t γ e ei vs) ⋆ (L.headMem vs ⋆ (L.whole t v ⋆ L.linkAt v vs))) from owns_agree h hv' hh hp
  cases vs with
  | nil => cases hu
  | cons u' vs =>
    rcases List.mem_cons.mp hu with rfl | hu
    · refine Owns.within (link_owns (vs := vs) hl hb') (Within.sepR (Within.sepL ?_))
      simp only [BumpLayout.headMem, BumpLayout.mem, hl.on, ite_true]
      exact Within.sepR (Within.refl _)
    · exact Owns.within (sealed_owns hl hb' hu) (Within.sepL (Within.sepR (Within.sepR (Within.sepL (Within.refl _)))))

/-- The nodes `vs` with the claims of their regions in the world `t`. -/
private def claimed (L : BumpLayout V) (t : STag) : List V → FAssn
  | [] => emp
  | v :: vs => (known (L.buf v).blk (L.buf v).A ⋆ (pclaim (L.buf v).ptr (L.buf v).ptr.off.toNat (L.buf v).fin t ⋆ L.mem v vs)) ⋆ claimed L t vs

/-- The claims of the regions come back at a later epoch. -/
private theorem sealed_revoke {M : GMap} : ∀ vs : List V,
    EUpd (gauthP γ (e + 1) M t ⋆ L.sealed γ e vs) (gauthP γ (e + 1) M t ⋆ claimed L t vs)
  | [] => EUpd.of_imp fun _ h => h
  | v :: vs => by
    simp only [BumpLayout.sealed, claimed]
    refine EUpd.trans (EUpd.of_ac (Q := (gauthP γ (e + 1) M t ⋆ pcrcpt (L.buf v).ptr (L.buf v).ptr.off.toNat (L.buf v).fin γ e) ⋆
      (known (L.buf v).blk (L.buf v).A ⋆ (L.mem v vs ⋆ L.sealed γ e vs))) (by ac_rfl)) ?_
    refine EUpd.trans (EUpd.frame (EUpd.prevokeC (Nat.lt_succ_self e))) ?_
    refine EUpd.trans (EUpd.of_ac (Q := (gauthP γ (e + 1) M t ⋆ L.sealed γ e vs) ⋆
      (known (L.buf v).blk (L.buf v).A ⋆ (pclaim (L.buf v).ptr (L.buf v).ptr.off.toNat (L.buf v).fin t ⋆ L.mem v vs))) (by ac_rfl)) ?_
    exact EUpd.trans (EUpd.frame (sealed_revoke vs)) (EUpd.of_ac (by ac_rfl))

/-- Two regions share no byte. -/
private def RegionsApart (L : BumpLayout V) (v u : V) : Prop :=
  (L.buf v).ptr.block = (L.buf u).ptr.block → (L.buf v).fin ≤ (L.buf u).ptr.off.toNat ∨ (L.buf u).fin ≤ (L.buf v).ptr.off.toNat ∨
    (L.buf v).fin ≤ (L.buf v).ptr.off.toNat ∨ (L.buf u).fin ≤ (L.buf u).ptr.off.toNat

private theorem claimed_within {u : V} : ∀ {vs : List V}, u ∈ vs →
    Within (pclaim (L.buf u).ptr (L.buf u).ptr.off.toNat (L.buf u).fin t) (claimed L t vs)
  | [], h => absurd h List.not_mem_nil
  | v :: vs, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact Within.sepL (Within.sepR (Within.sepL (Within.refl _)))
    · exact Within.sepR (claimed_within h)

private theorem claimed_apart {m : Mem} {rF : Res} : ∀ {vs : List V} {R : FAssn} {r : Res}, Holds m r rF →
    (claimed L t vs ⋆ R) r → Act r.gh.ls t → vs.Pairwise (RegionsApart L)
  | [], _, _, _, _, _ => List.Pairwise.nil
  | v :: vs, R, r, hh, h, ha => by
    have h := of_eq (Q := claimed L t vs ⋆ (pclaim (L.buf v).ptr (L.buf v).ptr.off.toNat (L.buf v).fin t ⋆
      (known (L.buf v).blk (L.buf v).A ⋆ (L.mem v vs ⋆ R)))) (by simp only [claimed]; ac_rfl) h
    refine List.Pairwise.cons (fun u hu hb => ?_) (claimed_apart hh h ha)
    obtain ⟨r₁, r₂, hd, rfl, h1, h2⟩ := h
    obtain ⟨R', h1⟩ := claimed_within hu r₁ h1
    have h := of_eq (Q := pclaim (L.buf v).ptr (L.buf u).ptr.off.toNat (L.buf u).fin t ⋆ (pclaim (L.buf v).ptr (L.buf v).ptr.off.toNat (L.buf v).fin t ⋆
      (R' ⋆ (known (L.buf v).blk (L.buf v).A ⋆ (L.mem v vs ⋆ R))))) (by rw [pclaim_rebase (lo := (L.buf u).ptr.off.toNat) (hi := (L.buf u).fin) hb]; ac_rfl)
      (show ((pclaim (L.buf u).ptr (L.buf u).ptr.off.toNat (L.buf u).fin t ⋆ R') ⋆
        (pclaim (L.buf v).ptr (L.buf v).ptr.off.toNat (L.buf v).fin t ⋆ (known (L.buf v).blk (L.buf v).A ⋆
          (L.mem v vs ⋆ R)))) _ from ⟨r₁, r₂, hd, rfl, h1, h2⟩)
    have := hh.pclaim_disjoint h ha
    omega

/-- **Every region is whole again**: its bytes come out of the junk, its share out of the shares. -/
private theorem claimed_whole : ∀ {vs : List V} {jh : Heap}, (∀ v ∈ vs, (L.buf v).Ok) → vs.Pairwise (RegionsApart L) →
    (∀ v ∈ vs, Heap.Covers (L.buf v).blk (L.buf v).ptr.off.toNat (L.buf v).fin jh) → L.Labels vs jh →
    EUpd (claimed L t vs ⋆ (sharesL t (vs.map L.lent) ⋆ JunkAt jh))
      (FAssn.ex fun jh' => ⟪∀ l c, jh' l = some c → jh l = some c⟫ ⋆ (JunkAt jh' ⋆ L.wholes t vs))
  | [], jh, _, _, _, _ => EUpd.of_imp fun _ h => ⟨jh, sep_lift.mpr ⟨fun _ _ h => h, of_eq (by
      simp only [claimed, sharesL, List.map_nil, BumpLayout.wholes, Zig.sep_emp_eq, Zig.emp_sep_eq]) h⟩⟩
  | v :: vs, jh, hok, hap, hcov, hlab => by
    have hself : v ∈ v :: vs := List.mem_cons_self ..
    have hv := hok v hself
    obtain ⟨hap1, hap2⟩ := List.pairwise_cons.mp hap
    let jc := jh.cut (L.buf v).blk (L.buf v).ptr.off.toNat ((L.buf v).ptr.off.toNat + (L.buf v).cap)
    have hcut : ∀ l c, jc l = some c → jh l = some c := fun l c h => by
      simp only [jc, Heap.cut] at h; split at h; cases h; exact h
    have hs : pshare (L.buf v).ptr (L.q v) (L.buf v).fin t = bshare (L.buf v).blk (L.q v) (L.buf v).fin t :=
      funext fun _ => propext (pshare_iff hv.blk)
    let bytes := FAssn.ex fun bs : Array Byte => ⟪bs.size = (L.buf v).cap⟫ ⋆ up (regionIn (L.buf v).ptr (L.buf v).A (L.buf v).S (L.buf v).K 1 bs)
    let X := known (L.buf v).blk (L.buf v).A ⋆ (pclaim (L.buf v).ptr (L.buf v).ptr.off.toNat (L.buf v).fin t ⋆ (L.mem v vs ⋆ pshare (L.buf v).ptr (L.q v) (L.buf v).fin t))
    refine EUpd.trans (EUpd.of_ac (Q := JunkAt jh ⋆ (claimed L t vs ⋆ (sharesL t (vs.map L.lent) ⋆ X)))
      (by simp only [claimed, List.map_cons, BumpLayout.lent, sharesL, X, hs]; ac_rfl)) ?_
    refine EUpd.trans (EUpd.frame (EUpd.junkRegionLab (n := (L.buf v).cap) (A := (L.buf v).A) (S := (L.buf v).S) (K := (L.buf v).K) hv.blk hv.off
      hv.kind (fun x c _ _ h => hlab v hself x c h) (hcov v hself))) ?_
    refine EUpd.trans (EUpd.of_ac (Q := (claimed L t vs ⋆ (sharesL t (vs.map L.lent) ⋆ JunkAt jc)) ⋆ (bytes ⋆ X))
      (by simp only [jc, bytes]; ac_rfl)) ?_
    refine EUpd.trans (EUpd.frame (claimed_whole (fun u hu => hok u (List.mem_cons_of_mem _ hu)) hap2
      (fun u hu x h1 h2 => ?_) (fun u hu x c h => hlab u (List.mem_cons_of_mem _ hu) x c (hcut _ _ h)))) ?_
    · have h := hcov u (List.mem_cons_of_mem _ hu) x h1 h2
      have hu' := hok u (List.mem_cons_of_mem _ hu)
      simp only [jc, Heap.cut]
      rw [if_neg]
      · exact h
      · rintro ⟨e, h3, h4⟩
        have := hap1 u hu (hv.blk.trans ((congrArg some e.symm).trans hu'.blk.symm))
        unfold BumpBuf.fin at *; omega
    · refine EUpd.trans (EUpd.of_imp fun _ h => sep_ex.mp h) (EUpd.exAll fun jh' => EUpd.trans
        (EUpd.of_imp fun _ h => sep_assoc h) (EUpd.lift fun hj => EUpd.of_imp fun _ h => ⟨jh', sep_lift.mpr
          ⟨fun l c h => hcut l c (hj l c h), of_eq ?_ h⟩⟩))
      simp only [BumpLayout.wholes, BumpLayout.whole, bytes, X]; ac_rfl

/-- **The reset**: the whole epoch token shows that no grant is out (`ledgerRcpts_epTok_empty`), so every
region is junk and the head's tail (`BumpFacts.cov`) and the shares kept are the shares that came with
the regions (`BumpFacts.acct`). The ledger moves to the next epoch (`ledger_bump`), which brings the
claims back (`EUpd.prevokeC`), so the regions are apart, and each comes out of the junk whole. `P`
witnesses the regions' world as active. -/
theorem bumps_release {P : FAssn} (hact : 1 < vs.length → ∀ r, P r → Act r.gh.ls t) :
    EUpd ((bumps L t vs γ e ei ⋆ epTok γ e Frac.one) ⋆ (L.headMem vs ⋆ P))
      (FAssn.ex fun jh => ⟪(∀ v ∈ vs, (L.buf v).Ok ∧ 0 < (L.q v).val) ∧ L.Labels vs jh⟫ ⋆
        (((gauthP γ (e + 1) GMap.empty t ⋆ LedgerRcpts γ (e + 1) GMap.empty) ⋆ (JunkAt jh ⋆ L.wholes t vs)) ⋆
          (epTok γ (e + 1) Frac.one ⋆ P))) := by
  refine EUpd.trans (EUpd.of_ac (Q := bumps L t vs γ e ei ⋆ (epTok γ e Frac.one ⋆ (L.headMem vs ⋆ P)))
    (by ac_rfl)) (bumps_elim fun w hw => ?_)
  refine EUpd.trans (EUpd.of_ac (Q := ((gauthP γ e w.M t ⋆ LedgerRcpts γ e w.M) ⋆ epTok γ e Frac.one) ⋆
    ((w.parts L t γ e ei vs ⋆ L.headMem vs) ⋆ P)) (by ac_rfl)) ?_
  refine EUpd.withFact (φ := w.M = GMap.empty) (fun m r rF hh hp hs =>
    ledgerRcpts_epTok_empty m r rF hh hp hs) fun hM => ?_
  rw [hM]
  refine EUpd.trans (EUpd.frame ledger_bump) (EUpd.trans (EUpd.frameL (EUpd.frame (seal_head hw))) ?_)
  refine EUpd.trans (EUpd.of_ac (sep_left_comm_eq _ _ _)) (EUpd.trans (EUpd.of_imp fun _ h => sep_ex.mp h)
    (EUpd.exAll fun jh => ?_))
  refine EUpd.trans (EUpd.of_imp fun _ h => sep_assoc h) (EUpd.lift fun ⟨hj1, hj2, hj3⟩ => ?_)
  refine EUpd.trans (EUpd.of_ac (Q := (gauthP γ (e + 1) GMap.empty t ⋆ L.sealed γ e vs) ⋆
    (sharesL t (w.kept L vs) ⋆ (JunkAt jh ⋆ ((LedgerRcpts γ (e + 1) GMap.empty ⋆ epTok γ (e + 1) Frac.one) ⋆ P))))
    (by ac_rfl)) (EUpd.trans (EUpd.frame (sealed_revoke vs)) ?_)
  have hok : ∀ v ∈ vs, (L.buf v).Ok := fun v hv => (hw.ok v hv).1
  have hlab : L.Labels vs jh := fun u hu x c hc => by
    rcases hj3 _ c hc with h | ⟨u', hu', hb, hA, hK⟩
    · exact hw.lab u hu x c h
    · have := hw.agree u' hu' u hu (hb.trans (hok u hu).blk.symm)
      exact ⟨hA.trans this.1, hK.trans this.2⟩
  refine EUpd.trans (EUpd.of_ac (Q := claimed L t vs ⋆ (P ⋆ (gauthP γ (e + 1) GMap.empty t ⋆
    (sharesL t (w.kept L vs) ⋆ (JunkAt jh ⋆ (LedgerRcpts γ (e + 1) GMap.empty ⋆ epTok γ (e + 1) Frac.one))))))
    (by ac_rfl)) ?_
  refine EUpd.withFact (φ := vs.Pairwise (RegionsApart L)) (fun m r rF hh h _ => ?_) fun hap => ?_
  · by_cases hl : 1 < vs.length
    case neg =>
      match vs, hl with
      | [], _ => exact List.Pairwise.nil
      | [_], _ => exact List.pairwise_singleton ..
      | _ :: _ :: _, hl => exact absurd hl (by simp)
    refine claimed_apart hh h ?_
    obtain ⟨r₁, _, -, rfl, -, ⟨r₂, r₃, -, rfl, h2, -⟩⟩ := h
    exact ((hact hl r₂ h2).mono (Ghost.ls_add _ _)).mono (Ghost.ls_add' _ _)
  refine EUpd.trans (EUpd.of_ac (Q := sharesL t (w.kept L vs) ⋆ (claimed L t vs ⋆ (P ⋆ (gauthP γ (e + 1) GMap.empty t ⋆
    (JunkAt jh ⋆ (LedgerRcpts γ (e + 1) GMap.empty ⋆ epTok γ (e + 1) Frac.one)))))) (by ac_rfl)) ?_
  refine EUpd.trans (EUpd.frame (EUpd.regroup (vs.map L.lent) _ (fun d hd => ?_) (fun b => ?_) fun d hd => ?_)) ?_
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hd; exact (hw.ok u hu).2
  · have := hw.acct b
    have e0 : ∀ n, grantsOn b GMap.empty n = 0 := fun n => by
      induction n with
      | zero => rfl
      | succ n ih => simp only [grantsOn, esum] at ih ⊢; rw [ih]; simp only [GMap.empty, grantOn]; grind
    rw [hM, e0] at this; grind
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hd
    cases vs with
    | nil => cases hu
    | cons v vs =>
      rcases List.mem_cons.mp hu with rfl | hu
      · exact le_maxOn (l := w.kept L (u :: vs)) (List.mem_cons_self ..)
      · obtain ⟨q, hq⟩ := hw.reach u hu
        exact le_maxOn (l := w.kept L (v :: vs)) (List.mem_cons_of_mem _ hq)
  refine EUpd.trans (EUpd.of_ac (Q := (claimed L t vs ⋆ (sharesL t (vs.map L.lent) ⋆ JunkAt jh)) ⋆
    ((gauthP γ (e + 1) GMap.empty t ⋆ LedgerRcpts γ (e + 1) GMap.empty) ⋆ (epTok γ (e + 1) Frac.one ⋆ P)))
    (by ac_rfl)) ?_
  refine EUpd.trans (EUpd.frame (claimed_whole hok hap (fun u hu x h1 h2 => ?_) hlab)) ?_
  · rcases hw.cov u hu x h1 h2 with h | ⟨i, h⟩ | ⟨u', hu', hb, h3, h4⟩
    · exact hj1 _ h
    · rw [hM] at h; exact h.elim
    · have e : (L.buf u').blk = (L.buf u).blk :=
        Option.some.inj ((hok u' (List.mem_of_mem_head? hu')).blk.symm.trans hb)
      exact e ▸ hj2 u' hu' x h3 h4
  · refine EUpd.trans (EUpd.of_imp fun _ h => sep_ex.mp h) (EUpd.exAll fun jh' => EUpd.trans
      (EUpd.of_imp fun _ h => sep_assoc h) (EUpd.lift fun hj => EUpd.of_imp fun _ h => ⟨jh', sep_lift.mpr
        ⟨⟨hw.ok, fun u hu x c h => hlab u hu x c (hj _ _ h)⟩, of_eq (by ac_rfl) h⟩⟩))

/-- **The state witnesses its tag** (`FAllocInv.act`), when the regions' world is active. -/
theorem bumps_act {P : FAssn} {r : Res} (hw : Within (bumps L t vs γ e ei) P) (hp : P r) (ht : Act r.gh.ls t) :
    Act r.gh.ls (some (γ, e)) := by
  obtain ⟨R, h⟩ := hw r hp
  obtain ⟨w, h⟩ := sep_ex.mp h
  exact act_gauthP (P := ((gauthP γ e w.M t ⋆ LedgerRcpts γ e w.M) ⋆ w.parts L t γ e ei vs) ⋆ R)
    (Within.sepL (Within.sepL (Within.sepL (Within.refl _)))) (sep_lift.mp (sep_assoc h)).2 ht

private theorem junk_join {P Q : FAssn} (h₁ : EUpd P Junk) (h₂ : EUpd Q Junk) : EUpd (P ⋆ Q) Junk :=
  EUpd.trans (EUpd.frame h₁) (EUpd.trans (EUpd.frameL h₂) (EUpd.of_imp fun _ h =>
    let ⟨_, h⟩ := sep_ex.mp h
    junk_absorb h))

/-- **Abandoned regions are junk**: a client that does not use its allocator again keeps the bytes
and forgets the ledger. -/
theorem bumps_junk (hh : ∀ v ∈ vs, ∀ us, EUpd (L.mem v us) Junk) : EUpd (bumps L t vs γ e ei) Junk := by
  have hsh : ∀ l : List Piece, EUpd (sharesL t l) Junk := fun l => by
    induction l with
    | nil => exact EUpd.of_imp fun _ h => junk_emp h
    | cons d l ih => exact EUpd.trans EUpd.bshare_drop ih
  have hse : ∀ {us : List V}, (∀ v ∈ us, ∀ us, EUpd (L.mem v us) Junk) → EUpd (L.sealed γ e us) Junk := fun {us} h => by
    induction us with
    | nil => exact EUpd.of_imp fun _ h => junk_emp h
    | cons v us ih =>
      refine EUpd.trans (EUpd.of_ac (Q := known (L.buf v).blk (L.buf v).A ⋆ (pcrcpt (L.buf v).ptr
        (L.buf v).ptr.off.toNat (L.buf v).fin γ e ⋆ (L.mem v us ⋆ L.sealed γ e us)))
        (by simp only [BumpLayout.sealed]; ac_rfl)) ?_
      exact Auto.known_drop.trans <| (EUpd.dropL fun _ h => pcrcpt_ghost h).trans <|
        junk_join (h v (List.mem_cons_self ..) us) (ih fun u hu => h u (List.mem_cons_of_mem _ hu))
  refine EUpd.trans (EUpd.of_imp fun _ h => sep_emp.mpr h) (bumps_elim fun w hw => ?_)
  rw [Zig.sep_emp_eq]
  have hd : EUpd (w.headParts L t γ e ei vs) Junk := by
    cases vs with
    | nil => exact EUpd.of_imp fun _ h => junk_emp h
    | cons v us =>
      have hs : pshare (L.buf v).ptr w.q (L.buf v).fin t = bshare (L.buf v).blk w.q (L.buf v).fin t :=
        funext fun _ => propext (pshare_iff (hw.ok v (List.mem_cons_self ..)).1.blk)
      refine EUpd.trans (EUpd.of_ac (Q := known (L.buf v).blk (L.buf v).A ⋆ (bshare (L.buf v).blk w.q (L.buf v).fin t ⋆
        (pclaim (L.buf v).ptr ((L.buf v).ptr.off.toNat + ei) (L.buf v).fin (some (γ, e)) ⋆
          (pcrcpt (L.buf v).ptr (L.buf v).ptr.off.toNat (L.buf v).fin γ e ⋆
            up (regionIn ((L.buf v).ptr.add (ei : Int)) (L.buf v).A (L.buf v).S (L.buf v).K 1 w.tail)))))
        (by simp only [BumpV.headParts, hs]; ac_rfl)) ?_
      exact Auto.known_drop.trans <| EUpd.bshare_drop.trans <| pclaim_drop.trans <|
        (EUpd.dropL fun _ h => pcrcpt_ghost h).trans <| EUpd.of_imp fun _ h =>
          junk_absorb (sep_mono_right (fun _ => junk_emp) (sep_emp.mpr h))
  refine EUpd.trans (EUpd.of_ac (sep_assoc_eq _ _ _)) (EUpd.gauthP_drop.trans <| EUpd.ledgerRcpts_drop.trans <|
    junk_join hd (junk_join (hse fun v hv => hh v (List.mem_of_mem_tail hv)) (junk_join (hsh w.pool)
      (EUpd.of_imp fun _ h => h.junk))))

/-- **An allocator over the family is a reset ledger** (`ZigLean/Sep/Alloc/ResetLedger.lean`): its state
is, for some value `x` of its own variables, its own memory `hdr x` next to the regions `vs x` at the
index `ei x`. A grant goes back by `bumps_free_other`. -/
def bumpsLedger {ι : Type} {I : FAllocInv} {hdr : ι → FAssn} {vs : ι → List V} {ei : ι → Nat}
    (hown : I.own = FAssn.ex fun x => hdr x ⋆ bumps L t (vs x) γ e (ei x)) (htok : I.tok = ledgerTok γ e)
    (hfee : I.fee = epFee γ e) (htag : I.tag = some (γ, e)) : ResetLedger I γ e where
  W := ι × BumpV
  M x := x.2.M
  F x := BumpFacts L (vs x.1) (ei x.1) x.2
  B x := hdr x.1 ⋆ x.2.parts L t γ e (ei x.1) (vs x.1)
  t := t
  TF _ _ _ _ _ _ _ _ := True
  own_eq := hown.trans <| funext fun r => propext
    ⟨fun ⟨i, h⟩ =>
      let ⟨w, h⟩ := sep_exR h
      ⟨(i, w), of_eq (by dsimp only; ac_rfl) h⟩,
     fun ⟨(i, w), h⟩ => ⟨i, sep_mono_right (fun _ x => ⟨w, x⟩) (of_eq (by dsimp only; ac_rfl) h)⟩⟩
  tok_eq := by
    rw [htok]
    funext p n k A S K q φ r
    exact propext ⟨fun h => sep_comm (sep_lift.mpr ⟨trivial, h⟩), fun h => (sep_lift.mp (sep_comm h)).2⟩
  fee_eq := hfee
  ret s k φ bs _ _ := by
    rw [hown, hfee]
    refine EUpd.ex fun i => ?_
    refine EUpd.trans (EUpd.of_imp (P' := FAssn.ex fun A => FAssn.ex fun S => FAssn.ex fun K => FAssn.ex fun q =>
      FAssn.ex fun j => pclaim s.ptr s.ptr.off.toNat (s.ptr.off.toNat + bs.size) (some (γ, e)) ⋆ (hdr i ⋆
        (bumps L t (vs i) γ e (ei i) ⋆ (gfrag γ e j (s.ptr, bs.size, q, A, K, φ) ⋆
          (up (regionIn s.ptr A S K (2 ^ k) bs) ⋆ pshare s.ptr q (s.ptr.off.toNat + bs.size) (some (γ, e)))))))
      fun _ h => ?_) (EUpd.exAll fun A => EUpd.exAll fun S => EUpd.exAll fun K => EUpd.exAll fun q =>
        EUpd.exAll fun j => EUpd.trans pclaim_drop (EUpd.trans (EUpd.frameL bumps_free_other)
          (EUpd.of_imp fun _ h => sep_mono_left (fun _ x => ⟨i, x⟩) (sep_assoc' h))))
    obtain ⟨A, h⟩ := sep_exR h
    obtain ⟨S, h⟩ := sep_exR h
    obtain ⟨K, h⟩ := sep_exR h
    obtain ⟨q, h⟩ := sep_exR h
    rw [htok, htag] at h
    have h := of_eq (Q := ledgerTok γ e s.ptr bs.size k A S K q φ ⋆ (pclaim s.ptr s.ptr.off.toNat
      (s.ptr.off.toNat + bs.size) (some (γ, e)) ⋆ (hdr i ⋆ (bumps L t (vs i) γ e (ei i) ⋆
        (up (regionIn s.ptr A S K (2 ^ k) bs) ⋆ pshare s.ptr q (s.ptr.off.toNat + bs.size) (some (γ, e)))))))
      (by ac_rfl) h
    obtain ⟨j, h⟩ := sep_ex.mp h
    exact ⟨A, S, K, q, j, of_eq (by ac_rfl) h⟩

/-! ## What `fsym` reads from the atom -/

attribute [fsym_upd] bumps_alloc bumps_free_last bumps_free_other bumps_shrink_last bumps_shrink_other
  bumps_grow_last

/-- The head's region lies in a block below the address space's end, and the index lies in it. -/
@[fsym_facts] theorem Auto.facts_bumps : Auto.AtomFacts (bumps L t (v :: vs) γ e ei)
    ((∃ b, (L.buf v).ptr.block = some b) ∧ 0 ≤ (L.buf v).ptr.off ∧ ei ≤ (L.buf v).cap ∧
      (L.buf v).A + ((L.buf v).ptr.off.toNat + (L.buf v).cap) < 2 ^ 64) := fun _ ⟨_, h⟩ =>
  let hw := (sep_lift.mp h).1
  let hv := (hw.ok v (List.mem_cons_self ..)).1
  ⟨⟨_, hv.blk⟩, hv.off, (hw.head v rfl).1, hv.addr⟩

/-- A grant at `p` starts in or after a region of its block. -/
def BumpLayout.Starts (L : BumpLayout V) (vs : List V) (p : Ptr) : Prop :=
  ∃ u ∈ vs, p.block = (L.buf u).ptr.block ∧ (L.buf u).ptr.off ≤ p.off

/-- An allocator with a grant has a region, and the grant is at a nonnegative offset. -/
@[fsym_facts] theorem MemFacts.bumps_gfrag {i n A : Nat} {p : Ptr} {q φ : Frac} {K : BlockKind} :
    MemFacts (bumps L t vs γ e ei ⋆ gfrag γ e i (p, n, q, A, K, φ)) (vs ≠ [] ∧ 0 ≤ p.off ∧ L.Starts vs p) :=
  fun m r rF hh h hs => by
    obtain ⟨w, h⟩ := sep_ex.mp h
    obtain ⟨hw, h⟩ := sep_lift.mp (sep_assoc h)
    obtain ⟨⟨u, hu, hb, -, -, ho⟩, -⟩ := hw.grants _ _ (ledger_grant_fact
      (X := LedgerRcpts γ e w.M ⋆ w.parts L t γ e ei vs) m r rF hh (of_eq (by ac_rfl) h) hs)
    exact ⟨List.ne_nil_of_mem hu, Int.le_trans (hw.ok u hu).1.off ho, u, hu, hb, ho⟩

/-- The head's block has its address. -/
@[fsym_provider] theorem AddrOf.bumps {b : BlockId} (hb : (L.buf v).ptr.block = some b) :
    AddrOf b (L.buf v).A (Zig.bumps L t (v :: vs) γ e ei) := fun m r rF hh ⟨w, h⟩ => by
  obtain ⟨hw, h⟩ := sep_lift.mp h
  obtain rfl : (L.buf v).blk = b := Option.some.inj ((hw.ok v (List.mem_cons_self ..)).1.blk.symm.trans hb)
  exact ((((AddrOf.known (A := (L.buf v).A)).sepL).sepL).sepR) m r rF hh h

/-- The head's block reaches the region's end, when the regions' world is active (the atom comes first: it
names the region whose block is asked). -/
@[fsym_provider] theorem Reaches.bumps {b : BlockId} {P : FAssn}
    (hw : Within (Zig.bumps L t (v :: vs) γ e ei) P) (hb : (L.buf v).ptr.block = some b) (ha : Active t P) :
    Reaches b ((L.buf v).ptr.off.toNat + (L.buf v).cap) P := fun m r rF hh hp => by
  obtain ⟨R, h⟩ := hw r hp
  obtain ⟨w, h⟩ := sep_ex.mp h
  have h := (sep_lift.mp (sep_assoc h)).2
  unfold BumpV.parts BumpV.headParts at h
  obtain ⟨blk, h1, -, h2, -⟩ := hh.pshareW
    (Within.sepL (Within.sepR (Within.sepL (Within.sepR (Within.sepL (Within.refl _)))))) h hb (ha r hp)
  exact ⟨blk, h1, h2⟩

/-- The state's ledger is at its epoch, so its grants' tag is active. -/
@[fsym_provider] theorem Active.bumps {P : FAssn} (hw : Within (Zig.bumps L t vs γ e ei) P) (ha : Active t P) :
    Active (some (γ, e)) P := fun r hp => bumps_act hw hp (ha r hp)

/-- **A grant's block is live from 8 bytes below the grant on**: the grant starts in
or after a region of its block, and the allocator owns the link word before that region (the head's
next to the atom, the others' in it). A layout's `Live` provider is this lemma at its link word. -/
theorem Live.bumps_grant [hl : L.Linked] {p : Ptr} {b : BlockId} {P : FAssn} (hs : L.Starts (v :: vs) p) (hw : Within (Zig.bumps L t (v :: vs) γ e ei) P)
    (hn : Within (L.linkAt v vs) P) (hb : p.block = some b) : Live b (p.off.toNat - 8) 0 P := fun m r rF hh hp => by
  obtain ⟨u, hu, hub, ho⟩ := hs
  have hbu := hub.symm.trans hb
  have hO : Owns b ((L.link u).off.toNat + 0) (L.buf u).A (L.buf u).K P := by
    rcases List.mem_cons.mp hu with rfl | hu
    · exact Owns.within (link_owns hl hbu) hn
    · refine Owns.within (X := Zig.bumps L t (v :: vs) γ e ei) (fun r' h => ?_) hw
      obtain ⟨w, h⟩ := h
      exact Owns.within (sealed_owns (γ := γ) (e := e) hl hbu hu)
        (Within.sepR (Within.sepR (Within.sepL (Within.refl _)))) r' (sep_lift.mp h).2
  obtain ⟨blk, h1, h2, -, h3, -⟩ := hO.block hh hp
  have := hl.off u
  exact ⟨blk, h1, h2, by omega, Nat.zero_le _⟩

end Upd

end Zig
