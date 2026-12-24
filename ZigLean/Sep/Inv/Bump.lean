import ZigLean.Sep.Inv.BumpList

/-!
# The bump-ledger family (P09, `docs/invariant-synthesis.md` §Layers, 3)

A **bump allocator** hands out grants from the front of one region and moves an index past them.
`bump t N γ e ei` is everything such an allocator owns besides the word that stores the index: the
family over a list of regions (`bumps`, `ZigLean/Sep/Inv/BumpList.lean`) at the list of the one region
`N` (`bumpBuf`), whose block's share is hidden. `N` (`BumpBuf`) is any region of any block, and `t` is
the tag of the world it came from (`none`, or a parent allocator's epoch).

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
-/

namespace Zig

open FAssn

/-! ## The state -/

/-- **The layout of one region**: a node is the share of the region's block that came with it, and has
no memory of its own (`bump`'s owner keeps the index). -/
def bumpBuf (N : BumpBuf) : BumpLayout Frac where
  buf _ := N
  q q := q
  node _ := N.ptr
  link _ := N.ptr
  hdr _ := emp
  linked := false

/-- **A bump region at index `ei`** (module doc): the family's state over one region. -/
@[fsym_atom] def bump (t : STag) (N : BumpBuf) (γ e ei : Nat) : FAssn :=
  FAssn.ex fun q : Frac => bumps (bumpBuf N) t [q] γ e ei

section Upd

variable {t : STag} {N : BumpBuf} {γ e ei : Nat}

/-- A step of the family at one region is a step of `bump`. -/
private theorem bump_step {e' ej : Nat} {R X : FAssn}
    (h : ∀ q, EUpd (bumps (bumpBuf N) t [q] γ e ei ⋆ R) (bumps (bumpBuf N) t [q] γ e' ej ⋆ X)) :
    EUpd (bump t N γ e ei ⋆ R) (bump t N γ e' ej ⋆ X) :=
  EUpd.ex fun q => EUpd.trans (h q) (EUpd.of_imp fun _ h => sep_mono_left (fun _ x => ⟨q, x⟩) h)

/-- The same next to a grant's token: the grant is in the region's block. -/
private theorem bump_step_grant {e' ej i n A : Nat} {p : Ptr} {q φ : Frac} {K : BlockKind} {R X : FAssn}
    (h : ∀ s, p.block = N.ptr.block → EUpd (bumps (bumpBuf N) t [s] γ e ei ⋆ (gfrag γ e i (p, n, q, A, K, φ) ⋆ R))
      (bumps (bumpBuf N) t [s] γ e' ej ⋆ X)) :
    EUpd (bump t N γ e ei ⋆ (gfrag γ e i (p, n, q, A, K, φ) ⋆ R)) (bump t N γ e' ej ⋆ X) :=
  bump_step fun s => bumps_elim_grant fun w hw hM => by
    obtain ⟨⟨u, hu, hb, -⟩, -⟩ := hw.grants _ _ hM
    exact EUpd.trans (EUpd.of_imp fun _ h => bumps_intro hw (of_eq (by ac_rfl) h)) (h s hb)

/-! ## The updates -/

/-- **A grant is carved** (`bumps_alloc`): the index moves to the grant's end `ej`. -/
theorem bump_alloc {p : Ptr} {ej a : Nat} {φ : Frac} (hb : p.block = N.ptr.block)
    (hlo : N.ptr.off + ei ≤ p.off) (hhi : p.off.toNat ≤ N.ptr.off.toNat + ej) (hcap : ej ≤ N.cap)
    (hal : (N.A + p.off.toNat) % a = 0) :
    EUpd (bump t N γ e ei ⋆ epFee γ e φ)
      (bump t N γ e ej ⋆ FAssn.ex fun bs : Array Byte => FAssn.ex fun q => FAssn.ex fun i =>
        ⟪bs.size = N.ptr.off.toNat + ej - p.off.toNat⟫ ⋆
        (up (regionIn p N.A N.S N.K a bs) ⋆ (gfrag γ e i (p, bs.size, q, N.A, N.K, φ) ⋆
          (pshare p q (p.off.toNat + bs.size) (some (γ, e)) ⋆
            pclaim p p.off.toNat (p.off.toNat + bs.size) (some (γ, e)))))) :=
  bump_step fun _ => bumps_alloc hb hlo hhi hcap hal

/-- **The last grant goes back** (`bumps_free_last`): the index moves back to its start `ej`. -/
theorem bump_free_last {i A S a ej : Nat} {p : Ptr} {q φ : Frac} {K : BlockKind} {bs : Array Byte}
    (hlast : p.off.toNat + bs.size = N.ptr.off.toNat + ei) (hej : N.ptr.off.toNat + ej = p.off.toNat) :
    EUpd (bump t N γ e ei ⋆ (gfrag γ e i (p, bs.size, q, A, K, φ) ⋆ (up (regionIn p A S K a bs) ⋆
        (pshare p q (p.off.toNat + bs.size) (some (γ, e)) ⋆
          pclaim p p.off.toNat (p.off.toNat + bs.size) (some (γ, e))))))
      (bump t N γ e ej ⋆ epFee γ e φ) :=
  bump_step_grant fun _ hb => bumps_free_last hb hlast hej

/-- **Any grant goes back** (`bumps_free_other`). -/
theorem bump_free_other {i A S a : Nat} {p : Ptr} {q φ : Frac} {K : BlockKind} {bs : Array Byte} :
    EUpd (bump t N γ e ei ⋆ (gfrag γ e i (p, bs.size, q, A, K, φ) ⋆ (up (regionIn p A S K a bs) ⋆
        pshare p q (p.off.toNat + bs.size) (some (γ, e)))))
      (bump t N γ e ei ⋆ epFee γ e φ) :=
  bump_step fun _ => bumps_free_other

/-- **The last grant shrinks** to `n` bytes (`bumps_shrink_last`): the index moves back to its new end
`ej`. -/
theorem bump_shrink_last {i A S n len ej : Nat} {p : Ptr} {q q' φ : Frac} {K : BlockKind}
    (hlast : p.off.toNat + len = N.ptr.off.toNat + ei) (hej : N.ptr.off.toNat + ej = p.off.toNat + n)
    (hn : n ≤ len) :
    EUpd (bump t N γ e ei ⋆ (gfrag γ e i (p, len, q, A, K, φ) ⋆ ((FAssn.ex fun tl : Array Byte =>
        ⟪tl.size = len - n⟫ ⋆ up (regionIn (p.add (n : Int)) A S K 1 tl)) ⋆
          (pshare p q' (p.off.toNat + len) (some (γ, e)) ⋆
            pclaim p (p.off.toNat + n) (p.off.toNat + len) (some (γ, e))))))
      (bump t N γ e ej ⋆ (gfrag γ e i (p, n, q, A, K, φ) ⋆ pshare p q' (p.off.toNat + n) (some (γ, e)))) :=
  bump_step_grant fun _ hb => bumps_shrink_last hb hlast hej hn

/-- **Any grant shrinks** to `n` bytes (`bumps_shrink_other`). -/
theorem bump_shrink_other {i A S n len : Nat} {p : Ptr} {q q' φ : Frac} {K : BlockKind} (hn : n ≤ len) :
    EUpd (bump t N γ e ei ⋆ (gfrag γ e i (p, len, q, A, K, φ) ⋆ ((FAssn.ex fun tl : Array Byte =>
        ⟪tl.size = len - n⟫ ⋆ up (regionIn (p.add (n : Int)) A S K 1 tl)) ⋆
          pshare p q' (p.off.toNat + len) (some (γ, e)))))
      (bump t N γ e ei ⋆ (gfrag γ e i (p, n, q, A, K, φ) ⋆ pshare p q' (p.off.toNat + n) (some (γ, e)))) :=
  bump_step fun _ => bumps_shrink_other hn

/-- **The last grant grows** to `n` bytes (`bumps_grow_last`): the index moves to its new end `ej`. -/
theorem bump_grow_last {i A n len ej : Nat} {p : Ptr} {q q' φ : Frac} {K : BlockKind}
    (hlast : p.off.toNat + len = N.ptr.off.toNat + ei) (hej : N.ptr.off.toNat + ej = p.off.toNat + n)
    (hn : len ≤ n) (hcap : ej ≤ N.cap) (hq : q'.val ≤ q.val) :
    EUpd (bump t N γ e ei ⋆ (gfrag γ e i (p, len, q, A, K, φ) ⋆ pshare p q' (p.off.toNat + len) (some (γ, e))))
      (bump t N γ e ej ⋆ (gfrag γ e i (p, n, q, A, K, φ) ⋆ (pshare p q' (p.off.toNat + n) (some (γ, e)) ⋆
        FAssn.ex fun tl : Array Byte => ⟪tl.size = n - len⟫ ⋆ (up (regionIn (p.add (len : Int)) A N.S K 1 tl) ⋆
          pclaim p (p.off.toNat + len) (p.off.toNat + n) (some (γ, e)))))) :=
  bump_step_grant fun _ hb => bumps_grow_last hb hlast hej hn hcap hq

/-- **Reset**: with the whole epoch token the region is whole again (`bumps_release`) and starts the
next epoch (`bumps_first`). -/
theorem bump_reset :
    EUpd (bump t N γ e ei ⋆ epTok γ e Frac.one) (bump t N γ (e + 1) 0 ⋆ epTok γ (e + 1) Frac.one) :=
  EUpd.ex fun q => by
    refine EUpd.trans (EUpd.of_imp (P' := (bumps (bumpBuf N) t [q] γ e ei ⋆ epTok γ e Frac.one) ⋆
      ((bumpBuf N).headMem [q] ⋆ emp)) fun _ h => of_eq (by
        simp only [BumpLayout.headMem, BumpLayout.mem, bumpBuf, Bool.false_eq_true, ite_false, Zig.sep_emp_eq]) h)
      (EUpd.trans (bumps_release fun hl => absurd hl (by simp)) (EUpd.exAll fun jh => EUpd.lift fun ⟨hok, hlab⟩ => ?_))
    have ⟨hN, hq⟩ := hok q (List.mem_cons_self ..)
    refine EUpd.trans (EUpd.of_ac ?_) (EUpd.trans (EUpd.frame (bumps_first hN hq hlab))
      (EUpd.of_imp fun _ h => sep_mono_left (fun _ x => ⟨q, x⟩) h))
    simp only [BumpLayout.wholes, BumpLayout.mem, bumpBuf, Bool.false_eq_true, ite_false, Zig.sep_emp_eq]

/-- **A new bump allocator**: a free region of a held block, with its claim in the world `t`,
starts a ledger at epoch `0`, whose whole epoch token is the owner's. -/
theorem bump_start {b : BlockId} {q : Frac} {bs : Array Byte} (hb : N.ptr.block = some b) (h0 : 0 ≤ N.ptr.off)
    (hA : N.A + N.fin < 2 ^ 64) (hs : bs.size = N.cap) :
    EUpd (known b N.A ⋆ (pshare N.ptr q N.fin t ⋆ (up (regionIn N.ptr N.A N.S N.K 1 bs) ⋆
        pclaim N.ptr N.ptr.off.toNat N.fin t)))
      (FAssn.ex fun γ => bump t N γ 0 0 ⋆ epTok γ 0 Frac.one) := by
  refine EUpd.withFact (φ := N.K ≠ .constGlobal ∧ 0 < q.val) (fun m r rF hh h hs => ?_) fun ⟨hK, hq⟩ => ?_
  · obtain ⟨r₁, r₂, -, -, -, ⟨r₃, r₄, -, -, h3, ⟨r₅, r₆, -, -, h5, -⟩⟩⟩ := h
    exact ⟨h5.1.2.1, ((pshare_iff hb).mp h3).1⟩
  have hbk : N.blk = b := by simp only [BumpBuf.blk, hb, Option.getD_some]
  refine EUpd.trans (ledger_new (t := t)) (EUpd.exAll fun γ => EUpd.trans (EUpd.of_imp (P' :=
    ((gauthP γ 0 GMap.empty t ⋆ LedgerRcpts γ 0 GMap.empty) ⋆ (JunkAt (fun _ => none) ⋆ (bumpBuf N).whole t q)) ⋆
      epTok γ 0 Frac.one) fun _ h => ?_) (EUpd.trans (EUpd.frame (bumps_first (L := bumpBuf N) (v := q)
        ⟨hbk ▸ hb, h0, hA, hK⟩ hq fun _ _ _ _ h => by cases h)) (EUpd.of_imp fun _ h =>
          ⟨γ, sep_mono_left (fun _ x => ⟨q, x⟩) h⟩)))
  have h := of_eq (Q := up (regionIn N.ptr N.A N.S N.K 1 bs) ⋆ (((gauthP γ 0 GMap.empty t ⋆ LedgerRcpts γ 0 GMap.empty) ⋆
    JunkAt (fun _ => none)) ⋆ (epTok γ 0 Frac.one ⋆ (known b N.A ⋆ (pshare N.ptr q N.fin t ⋆
      pclaim N.ptr N.ptr.off.toNat N.fin t))))) (by ac_rfl) h
  have h := sep_mono_left (Q := FAssn.ex fun bs : Array Byte => ⟪bs.size = N.cap⟫ ⋆ up (regionIn N.ptr N.A N.S N.K 1 bs))
    (fun _ x => ⟨bs, sep_lift.mpr ⟨hs, x⟩⟩) h
  exact of_eq (by simp only [BumpLayout.whole, bumpBuf, hbk]; ac_rfl) h

/-- **The state witnesses its tag** (`FAllocInv.act`), when the region's world is active. -/
theorem bump_act {P : FAssn} {r : Res} (hw : Within (bump t N γ e ei) P) (hp : P r) (ht : Act r.gh.ls t) :
    Act r.gh.ls (some (γ, e)) := by
  obtain ⟨R, h⟩ := hw r hp
  obtain ⟨q, h⟩ := sep_ex.mp h
  exact bumps_act (Within.sepL (Within.refl _)) h ht

/-- **An abandoned region is junk** (`bumps_junk`): a client that does not use its allocator again keeps
the region's bytes and forgets the ledger. -/
theorem bump_junk : EUpd (bump t N γ e ei) Junk :=
  EUpd.exAll fun _ => bumps_junk fun _ _ _ => EUpd.of_imp fun _ h => junk_emp (of_eq (by
    simp only [BumpLayout.mem, bumpBuf, Bool.false_eq_true, ite_false, Zig.sep_emp_eq]) h)

/-! ## What `fsym` reads from the atom -/

attribute [fsym_upd] bump_alloc bump_free_last bump_free_other bump_shrink_last bump_shrink_other
  bump_grow_last bump_reset bump_start bump_junk

/-- The region lies in a block below the address space's end, and the index lies in the region. -/
@[fsym_facts] theorem Auto.facts_bump : Auto.AtomFacts (bump t N γ e ei)
    ((∃ b, N.ptr.block = some b) ∧ 0 ≤ N.ptr.off ∧ ei ≤ N.cap ∧
      N.A + (N.ptr.off.toNat + N.cap) < 2 ^ 64) := fun r ⟨_, h⟩ => Auto.facts_bumps r h

/-- **The grant that a token names lies in the region.** -/
@[fsym_facts] theorem MemFacts.bump_gfrag {i n A : Nat} {p : Ptr} {q φ : Frac} {K : BlockKind} :
    MemFacts (bump t N γ e ei ⋆ gfrag γ e i (p, n, q, A, K, φ))
      (p.block = N.ptr.block ∧ A = N.A ∧ K.norm = N.K.norm ∧ N.ptr.off ≤ p.off ∧
        p.off.toNat + n ≤ N.ptr.off.toNat + N.cap) := fun m r rF hh h hs => by
  obtain ⟨_, h⟩ := sep_ex.mp h
  obtain ⟨⟨_, _, hb, hA, hK, ho⟩, _, _, _, he⟩ := bumps_grant m r rF hh h hs
  exact ⟨hb, hA, hK, ho, he⟩

/-- The region's block has its address. -/
@[fsym_provider] theorem AddrOf.bump {b : BlockId} (hb : N.ptr.block = some b) :
    AddrOf b N.A (Zig.bump t N γ e ei) := fun m r rF hh ⟨q, h⟩ =>
  AddrOf.bumps (L := bumpBuf N) (v := q) hb m r rF hh h

/-- The region's block reaches the region's end, when the region's world is active. -/
@[fsym_provider] theorem Reaches.bump {b : BlockId} {P : FAssn} (hb : N.ptr.block = some b)
    (hw : Within (Zig.bump t N γ e ei) P) (ha : Active t P) :
    Reaches b (N.ptr.off.toNat + N.cap) P := fun m r rF hh hp => by
  obtain ⟨R, h⟩ := hw r hp
  obtain ⟨q, h⟩ := sep_ex.mp h
  exact Reaches.bumps (L := bumpBuf N) (v := q) (P := fun r' => r' = r) hb (by rintro _ rfl; exact ⟨R, h⟩)
    (by rintro _ rfl; exact ha _ hp) m r rF hh rfl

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
  W := BitVec w × Frac × BumpV
  M x := x.2.2.M
  F x := BumpFacts (bumpBuf N) [x.2.1] x.1.toNat x.2.2
  B x := hdr x.1 ⋆ x.2.2.parts (bumpBuf N) t γ e x.1.toNat [x.2.1]
  t := t
  TF _ _ _ _ _ _ _ _ := True
  own_eq := funext fun r => propext
    ⟨fun ⟨i, h⟩ =>
      let ⟨q, h⟩ := sep_exR h
      let ⟨w, h⟩ := sep_exR h
      ⟨(i, q, w), of_eq (by dsimp only; ac_rfl) h⟩,
     fun ⟨(i, q, w), h⟩ => ⟨i, sep_mono_right (fun _ x => ⟨q, w, x⟩) (of_eq (by dsimp only; ac_rfl) h)⟩⟩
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

