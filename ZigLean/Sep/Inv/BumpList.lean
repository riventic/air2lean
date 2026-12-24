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
| `bumps_push` | a region whole joins the list as its head, the old head's tail becomes junk |
| `bumps_release` | the whole epoch token: no grant is out, every region is whole again, with its claim and its share, at the next epoch |
| `bumps_new` | a new ledger with no region |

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
  linked : Bool := true

variable {V : Type}

/-- The link word of `v`, when the nodes `vs` follow it. -/
def BumpLayout.linkAt (L : BumpLayout V) (v : V) (vs : List V) : FAssn :=
  up (regionIn (L.link v) (L.buf v).A (L.buf v).S (L.buf v).K 8 (Enc.encode (vs.head?.map L.node)))

/-- The memory of the sealed nodes `vs`. -/
def BumpLayout.sealed (L : BumpLayout V) (t : STag) (γ e : Nat) : List V → FAssn
  | [] => emp
  | v :: vs => (known (L.buf v).blk (L.buf v).A ⋆ (pcrcpt (L.buf v).ptr (L.buf v).ptr.off.toNat (L.buf v).fin γ e ⋆
      (L.hdr v ⋆ if L.linked then L.linkAt v vs else emp))) ⋆ L.sealed t γ e vs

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

/-- The head's resources over the variables, without the ledger. -/
def BumpV.headParts (L : BumpLayout V) (t : STag) (γ e ei : Nat) (w : BumpV) : List V → FAssn
  | [] => emp
  | v :: _ => known (L.buf v).blk (L.buf v).A ⋆ (pshare (L.buf v).ptr w.q (L.buf v).fin t ⋆
      (up (regionIn ((L.buf v).ptr.add (ei : Int)) (L.buf v).A (L.buf v).S (L.buf v).K 1 w.tail) ⋆
        (pclaim (L.buf v).ptr ((L.buf v).ptr.off.toNat + ei) (L.buf v).fin (some (γ, e)) ⋆
          pcrcpt (L.buf v).ptr (L.buf v).ptr.off.toNat (L.buf v).fin γ e)))

/-- The resources over the variables, without the ledger. -/
def BumpV.parts (L : BumpLayout V) (t : STag) (γ e ei : Nat) (w : BumpV) (vs : List V) : FAssn :=
  w.headParts L t γ e ei vs ⋆ (L.sealed t γ e vs.tail ⋆ (sharesL t w.pool ⋆ JunkAt w.jh))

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
    (hpool : ∀ y ∈ w.pool, y ∈ w'.pool) : BumpFacts L (v :: vs) ej w' where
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
    (L.sealed t γ e vs ⋆ sharesL t pool))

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
      split <;> grind) (fun _ h => h)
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
start `ej`. -/
theorem bumps_free_last {i A S a ej : Nat} {p : Ptr} {q φ : Frac} {K : BlockKind} {bs : Array Byte}
    (hb : p.block = (L.buf v).ptr.block) (hlast : p.off.toNat + bs.size = (L.buf v).ptr.off.toNat + ei)
    (hej : (L.buf v).ptr.off.toNat + ej = p.off.toNat) :
    EUpd (bumps L t (v :: vs) γ e ei ⋆ (gfrag γ e i (p, bs.size, q, A, K, φ) ⋆ (up (regionIn p A S K a bs) ⋆
        (pshare p q (p.off.toNat + bs.size) (some (γ, e)) ⋆
          pclaim p p.off.toNat (p.off.toNat + bs.size) (some (γ, e))))))
      (bumps L t (v :: vs) γ e ej ⋆ epFee γ e φ) := by
  refine bumps_elim_grant fun w hw hM => ?_
  obtain ⟨rfl, hK⟩ := hw.labels (hw.grants _ _ hM) hb
  obtain ⟨b, hpb, hp0, -⟩ := hw.grant hM
  have hv := (hw.ok v (List.mem_cons_self ..)).1
  have h0 := hv.off
  have hle := (hw.head v rfl).1
  have hsz := (hw.head v rfl).2
  let F := known (L.buf v).blk (L.buf v).A ⋆ (pcrcpt (L.buf v).ptr (L.buf v).ptr.off.toNat (L.buf v).fin γ e ⋆ (JunkAt w.jh ⋆
    (pshare (L.buf v).ptr w.q (L.buf v).fin t ⋆ L.sealed t γ e vs)))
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
      (pcrcpt (L.buf v).ptr (L.buf v).ptr.off.toNat (L.buf v).fin γ e ⋆ L.sealed t γ e vs))))
  refine EUpd.trans (EUpd.of_ac (Q := (up (regionIn p A S K a bs) ⋆ JunkAt w.jh) ⋆ ((gauthP γ e w.M t ⋆
      (gfrag γ e i (p, bs.size, q, A, K, φ) ⋆ (pshare p q (p.off.toNat + bs.size) (some (γ, e)) ⋆
        (LedgerRcpts γ e w.M ⋆ sharesL t w.pool)))) ⋆ F))
    (by simp only [parts_cons, restOf, F]; ac_rfl)) ?_
  refine EUpd.trans (junk_give (p := p) (lo := 0) hp0 rfl (by omega))
    (EUpd.exAll fun jh' => EUpd.lift fun ⟨hg, hf⟩ => ?_)
  refine EUpd.trans (EUpd.frameL (EUpd.frame (ledger_back hpb))) (EUpd.of_imp fun _ h => ?_)
  obtain ⟨k, h⟩ := sep_ex.mp (sep_left_comm h)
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
index moves back to the grant's new end `ej`. `q'` is the client's part of the grant's share. -/
theorem bumps_shrink_last {i A S n len ej : Nat} {p : Ptr} {q q' φ : Frac} {K : BlockKind}
    (hb : p.block = (L.buf v).ptr.block) (hlast : p.off.toNat + len = (L.buf v).ptr.off.toNat + ei)
    (hej : (L.buf v).ptr.off.toNat + ej = p.off.toNat + n) (hn : n ≤ len) :
    EUpd (bumps L t (v :: vs) γ e ei ⋆ (gfrag γ e i (p, len, q, A, K, φ) ⋆ ((FAssn.ex fun tl : Array Byte =>
        ⟪tl.size = len - n⟫ ⋆ up (regionIn (p.add (n : Int)) A S K 1 tl)) ⋆
          (pshare p q' (p.off.toNat + len) (some (γ, e)) ⋆
            pclaim p (p.off.toNat + n) (p.off.toNat + len) (some (γ, e))))))
      (bumps L t (v :: vs) γ e ej ⋆ (gfrag γ e i (p, n, q, A, K, φ) ⋆
        pshare p q' (p.off.toNat + n) (some (γ, e)))) := by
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
index moves to the grant's new end `ej`. -/
theorem bumps_grow_last {i A n len ej : Nat} {p : Ptr} {q q' φ : Frac} {K : BlockKind}
    (hb : p.block = (L.buf v).ptr.block) (hlast : p.off.toNat + len = (L.buf v).ptr.off.toNat + ei)
    (hej : (L.buf v).ptr.off.toNat + ej = p.off.toNat + n) (hn : len ≤ n) (hcap : ej ≤ (L.buf v).cap) (hq : q'.val ≤ q.val) :
    EUpd (bumps L t (v :: vs) γ e ei ⋆ (gfrag γ e i (p, len, q, A, K, φ) ⋆
        pshare p q' (p.off.toNat + len) (some (γ, e))))
      (bumps L t (v :: vs) γ e ej ⋆ (gfrag γ e i (p, n, q, A, K, φ) ⋆ (pshare p q' (p.off.toNat + n) (some (γ, e)) ⋆
        FAssn.ex fun tl : Array Byte => ⟪tl.size = n - len⟫ ⋆ (up (regionIn (p.add (len : Int)) A (L.buf v).S K 1 tl) ⋆
          pclaim p (p.off.toNat + len) (p.off.toNat + n) (some (γ, e)))))) := by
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

end Upd

end Zig
