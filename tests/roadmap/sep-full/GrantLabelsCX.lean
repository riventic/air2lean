import ZigLean.Sep.Alloc.GrantFields
import ZigLean.Sep.Core.WitnessStart

/-!
# Why the rest of a struct's grant keeps its block's labels (ledger row `struct-grant-no-padding`)

An allocator's token names the address and the kind of its grant's block, and the struct's fields
(`ptsFields`) hide both. `FAllocInv.fieldsRest` keeps them as knowledge (`blockLabels`: `known b A`
and `knownKind b K`), so that the fields and the rest are the grant again
(`EUpd.grantedAs_of_fields`). For a struct without padding (`Pair`), in the memory at program start
with one global of 16 bytes that holds two grants of a `Pair` (`two_grants`):

* `address_needed`, `kind_needed`: with only the other of the two facts, the fields and the rest do
  not give the grant back. The rest's token can then name an address (a kind) that is not the block's.
* `grants_apart`: the fields of one grant and the rest of the other are not a grant, although both
  rests have the same labels: the knowledge is not exclusive (`Persistent.dup`), the cells are.
-/

namespace Zig.GrantLabelsCX
open FAssn Witness

/-- A struct without padding. -/
structure Pair where
  a : BitVec 32
  b : BitVec 32

instance : Enc Pair :=
  Enc.record 8 4 (fun (v : Pair) => (v.a, v.b)) (fun t => ({ a := t.1, b := t.2 } : Pair))
    (.cons 0 (inferInstance : Enc (BitVec 32)) (.last 4 (inferInstance : Enc (BitVec 32))))

theorem fits : Enc.IsRecord.Fits Pair 2 := ⟨by decide, by decide⟩

/-- An allocator whose token holds for a grant in a block with the labels `φ`. -/
def inv (φ : Nat → BlockKind → Prop) : FAllocInv where
  own := emp
  tok := fun _ _ _ A _ K _ _ => ⟪φ A K⟫

/-- The rest of a `Pair`'s grant that keeps `L` of the labels. -/
def restWith (L : Ptr → Nat → BlockKind → FAssn) (I : FAllocInv) (p : Ptr) : FAssn :=
  FAssn.ex fun A => FAssn.ex fun S => FAssn.ex fun K => FAssn.ex fun q =>
    L p A K ⋆ up (gapsIn Pair p A S K (2 ^ 2)) ⋆ (I.tok p (Enc.size Pair) 2 A S K q Frac.one ⋆
      (pshare p q (p.off.toNat + Enc.size Pair) I.tag ⋆
        pclaim p p.off.toNat (p.off.toNat + Enc.size Pair) I.tag))

/-- With both labels it is the library's. -/
example (I : FAllocInv) (p : Ptr) :
    restWith (fun p A K => blockLabels p (Enc.size Pair) A K) I p = I.fieldsRest Pair 2 Frac.one p := rfl

/-- Only the kind. -/
def onlyKind (p : Ptr) (_A : Nat) (K : BlockKind) : FAssn :=
  FAssn.ex fun b => ⟪p.block = some b⟫ ⋆ knownKind b K

/-- Only the address. -/
def onlyAddress (p : Ptr) (A : Nat) (_K : BlockKind) : FAssn :=
  FAssn.ex fun b => ⟪p.block = some b⟫ ⋆ known b A

/-! ## The memory: one global of 16 bytes with two grants -/

def p : Ptr := ⟨some 0, 0⟩
def p' : Ptr := ⟨some 0, 8⟩
def zero : Pair := ⟨0, 0⟩
def bytes : Array Byte := Array.replicate 16 (.int 0)
def gs : List (Array Byte × Nat × BlockKind) := [(bytes, 8, .global)]

/-- An allocator that asks nothing. -/
abbrev any : FAllocInv := inv fun _ _ => True

/-- Eight zero bytes with their share and claim are the grant of a `Pair`. -/
theorem grant_intro {q : Ptr} {A S : Nat} {K : BlockKind} {f : Frac} {bs : Array Byte} {r : Res}
    (hbs : bs = Array.replicate 8 (.int 0))
    (h : (up (regionIn q A S K 4 bs) ⋆ (pshare q f (q.off.toNat + 8) ⋆
      pclaim q q.off.toNat (q.off.toNat + 8))) r) : any.grantedAs q 2 Frac.one zero r := by
  subst hbs
  refine ⟨Array.replicate 8 (.int 0), sep_lift.mpr ⟨rfl, sep_assoc' (sep_lift.mpr
    ⟨result_eq _ (by decide), sep_lift.mpr ⟨result_eq _ (by decide), A, S, K, f, ?_⟩⟩)⟩⟩
  exact sep_mono_right (fun _ h => sep_lift.mpr ⟨trivial, h⟩) h

/-- **One block holds two grants**, and its address is not 0. -/
theorem two_grants : ∃ A, 0 < A ∧ FAdmit (blockLabels p 8 A .global ⋆
    (any.grantedAs p 2 Frac.one zero ⋆ any.grantedAs p' 2 Frac.one zero)) := by
  have h := (FAdmit.Start.init_claims default gs (by decide) (by decide)).toFAdmit
  -- the global's block: bytes, extent and claim
  obtain ⟨A, h⟩ := FAdmit.ex (P := fun A => (⟪0 < A ∧ A % 8 = 0⟫ ⋆ (up (regionIn p A 16 .global 4 bytes) ⋆
      (bauth 0 16 .global Frac.one ⋆ bclaim 0 0 16))) ⋆ (known 0 A ⋆ plain)) (h.mono fun r h => by
    have h : (((gblock 0 bytes 8 .global ⋆ emp) ⋆ plain) ⋆ (bclaim 0 0 16 ⋆ emp)) r := h
    rw [sep_emp_eq, sep_emp_eq] at h
    have h := ac_cast (Q := gblock 0 bytes 8 .global ⋆ (plain ⋆ bclaim 0 0 16)) h (by ac_rfl)
    obtain ⟨A, h⟩ := sep_ex.mp h
    obtain ⟨⟨h0, ha⟩, h⟩ := sep_lift.mp (sep_assoc h)
    have ha := ha (by decide)
    have h : ((up (bytesAt p A 16 .global bytes) ⋆ (known 0 A ⋆ bauth 0 16 .global Frac.one)) ⋆
      (plain ⋆ bclaim 0 0 16)) r := h
    exact ⟨A, ac_cast (P := ⟪0 < A ∧ A % 8 = 0⟫ ⋆ ((up (regionIn p A 16 .global 4 bytes) ⋆
      (known 0 A ⋆ bauth 0 16 .global Frac.one)) ⋆ (plain ⋆ bclaim 0 0 16)))
      (sep_lift.mpr ⟨⟨h0, ha⟩, sep_mono_left (fun _ h => sep_mono_left (fun _ h =>
        ⟨⟨by show (A + 0) % 4 = 0; omega, by decide, h.1⟩, h.2⟩) h) h⟩) (by ac_rfl)⟩)
  obtain ⟨m, r, rF, hh, h, hs, -⟩ := h.frame
  obtain ⟨⟨h0, ha⟩, h⟩ := sep_lift.mp h
  refine ⟨A, h0, FAdmit.frame (R := bauth 0 16 .global Frac.one.half.half) ?_⟩
  refine FAdmit.eupd (P := up (regionIn p A 16 .global 4 bytes) ⋆
    (bauth 0 16 .global Frac.one ⋆ bclaim 0 0 16)) ⟨m, r, rF, hh, h, hs, trivial⟩ ?_
  -- a share of each half, lent off the extent; the labels of the block
  have lend {f : Frac} (k : Nat) (hf : 0 < f.val) (hk : k ≤ 16) :
      EUpd (bauth 0 16 .global f) (bauth 0 16 .global f.half ⋆ bshare 0 f.half k) := by
    have h := EUpd.lend (b := 0) (S := 16) (K := .global) (q₁ := f.half) hk (Frac.half_pos hf)
    rwa [Frac.half_add_half] at h
  refine (EUpd.frame EUpd.blockLabels_intro).trans ((EUpd.frameL (EUpd.frame ((lend 8 (by decide)
    (by decide)).trans (EUpd.frame (lend 16 (Frac.half_pos (by decide)) (by decide)))))).trans
      (EUpd.of_imp fun r h => ?_))
  have h : (up (regionIn p A 16 .global 4 bytes) ⋆ (blockLabels p 8 A .global ⋆
      (bauth 0 16 .global Frac.one.half.half ⋆ bshare 0 Frac.one.half.half 16 ⋆
        bshare 0 Frac.one.half 8 ⋆ bclaim 0 0 16))) r := ac_cast (P := (blockLabels p 8 A .global ⋆
    up (regionIn p A 16 .global 4 bytes)) ⋆ (((bauth 0 16 .global Frac.one.half.half ⋆
      bshare 0 Frac.one.half.half 16) ⋆ bshare 0 Frac.one.half 8) ⋆ bclaim 0 0 16)) h (by ac_rfl)
  rw [← bclaim_split (m := 8) (by decide) (by decide)] at h
  have h : ((up (regionIn p A 16 .global 4 (bytes.extract 0 8)) ⋆
      up (regionIn p' A 16 .global 4 (bytes.extract 8 16))) ⋆ (blockLabels p 8 A .global ⋆
      (bauth 0 16 .global Frac.one.half.half ⋆ bshare 0 Frac.one.half.half 16 ⋆
        bshare 0 Frac.one.half 8 ⋆ (bclaim 0 0 8 ⋆ bclaim 0 8 16)))) r :=
    sep_mono_left (fun _ h => up_sep (up_imp (fun _ h => Region.regionIn_split h (k := 8) (a' := 4)
      (by decide) (by show (A + 0 + 8) % 4 = 0; omega)) h)) h
  have h : ((blockLabels p 8 A .global ⋆ ((up (regionIn p A 16 .global 4 (bytes.extract 0 8)) ⋆
      (bshare 0 Frac.one.half 8 ⋆ bclaim 0 0 8)) ⋆ (up (regionIn p' A 16 .global 4 (bytes.extract 8 16)) ⋆
        (bshare 0 Frac.one.half.half 16 ⋆ bclaim 0 8 16)))) ⋆ bauth 0 16 .global Frac.one.half.half) r :=
    ac_cast h (by ac_rfl)
  have hp {q : Ptr} {f : Frac} {k lo hi : Nat} (hq : q.block = some 0) {r : Res}
      (h : (bshare 0 f k ⋆ bclaim 0 lo hi) r) : (pshare q f k ⋆ pclaim q lo hi) r :=
    sep_mono (fun _ h => ⟨0, sep_lift.mpr ⟨hq, h⟩⟩) (fun _ h => ⟨0, sep_lift.mpr ⟨hq, h⟩⟩) h
  exact sep_mono_left (fun _ h => sep_mono_right (fun _ h => sep_mono
    (fun _ h => grant_intro (q := p) (f := Frac.one.half) (by simp [bytes])
      (sep_mono_right (fun _ h => hp rfl h) h))
    (fun _ h => grant_intro (q := p') (f := Frac.one.half.half) (by simp [bytes])
      (sep_mono_right (fun _ h => hp rfl h) h)) h) h) h

/-! ## The two facts -/

/-- The labels of a granted region are its block's. -/
theorem labels_true {φ : Nat → BlockKind → Prop} {q : Ptr} {A : Nat} {K : BlockKind}
    (h : FAdmit (blockLabels q 8 A K ⋆ (inv φ).grantedAs q 2 Frac.one zero)) :
    ∃ K', φ A K' ∧ K'.norm = K.norm := by
  obtain ⟨m, r, rF, hh, h, -, -⟩ := h
  have hl := fun b hb => Holds.blockLabels (b := b) hh h (by decide) hb
  obtain ⟨r₁, r₂, hd, rfl, h1, h2⟩ := h
  obtain ⟨bs, hsz, A', S, K', f, r₃, r₄, hd', rfl, hr, ht⟩ := FAllocInv.granted_of_grantedAs fits h2
  have hsz : bs.size = 8 := hsz
  obtain ⟨hφ, -⟩ := sep_lift.mp ht
  obtain ⟨b, hb, -, -⟩ := id hr.1.2.2
  obtain ⟨blk, e, a, k⟩ := hl b hb
  obtain ⟨blk', e', -, -, -, a', k'⟩ := (Owns.within (Owns.region (i := 0) hb (by omega))
    (Within.sepR (Within.sepL (Within.refl _)))).block hh
      (⟨r₁, _, hd, rfl, h1, r₃, r₄, hd', rfl, hr, ht⟩ : (blockLabels q 8 A K ⋆
        (up (regionIn q A' S K' (2 ^ 2) bs) ⋆ _)) _)
  rw [e] at e'; cases e'
  obtain rfl : A = A' := a.symm.trans a'
  exact ⟨K', hφ, k'.symm.trans k⟩

/-- A `Pair` has no byte outside its fields. -/
theorem no_gap (i : Nat) : (decide (i < Enc.size Pair) &&
    !inRanges (Enc.IsRecord.parts (T := Pair)).ranges i) = false := by
  show (decide (i < 8) && !inRanges [(0, 4), (4, 4)] i) = false
  rw [Bool.eq_false_iff]; simp [inRanges]; omega

/-- The rest that keeps `L` can name the labels `fA A`, `fK K` for `A`, `K`: no cell of it has a
label. -/
theorem rest_other {L : Ptr → Nat → BlockKind → FAssn} {φ : Nat → BlockKind → Prop} (fA : Nat → Nat)
    (fK : BlockKind → BlockKind) (hA : ∀ A, (A + 0) % 4 = 0 → (fA A + 0) % 4 = 0)
    (hK : ∀ K, K ≠ .constGlobal → fK K ≠ .constGlobal) (hφ : ∀ A K, φ (fA A) (fK K))
    (hL : ∀ A K, EUpd (blockLabels p 8 A K) (L p (fA A) (fK K))) :
    EUpd (any.fieldsRest Pair 2 Frac.one p) (restWith L (inv φ) p) :=
  EUpd.exAll fun A => EUpd.exAll fun S => EUpd.exAll fun K => EUpd.exAll fun q =>
    (EUpd.frame (hL A K)).trans (EUpd.of_imp fun _ h => ⟨fA A, S, fK K, q, sep_mono_right
      (fun _ h => sep_mono (fun _ ⟨⟨ha, hk, f, b, hb, h0, hl⟩, h2⟩ => ⟨⟨hA A ha, hK K hk, f, b, hb, h0,
        fun l => by rw [hl]; simp only [no_gap]; simp⟩, h2⟩)
        (fun _ h => sep_mono_left (fun _ h => ⟨hφ A K, h.2⟩) h) h) h⟩)

/-- If the fields and the rest that keeps `L` gave the grant, its token would name the block's own
labels. -/
theorem not_back {L : Ptr → Nat → BlockKind → FAssn} {φ : Nat → BlockKind → Prop}
    (hr : EUpd (any.fieldsRest Pair 2 Frac.one p) (restWith L (inv φ) p))
    (h : EUpd (ptsFields p zero ⋆ restWith L (inv φ) p) ((inv φ).grantedAs p 2 Frac.one zero)) :
    ∃ A, 0 < A ∧ ∃ K, φ A K ∧ K.norm = BlockKind.global := by
  obtain ⟨A, h0, ha⟩ := two_grants
  exact ⟨A, h0, labels_true ((ha.mono fun _ h => sep_assoc' h).frame.eupd
    (EUpd.frameL ((EUpd.fields_of_grantedAs fits).trans ((EUpd.frameL hr).trans h))))⟩

/-- **The address is needed**: the token names the address 0, which no block has. -/
theorem address_needed : ¬ ∀ (I : FAllocInv) (v : Pair),
    EUpd (ptsFields p v ⋆ restWith onlyKind I p) (I.grantedAs p 2 Frac.one v) := fun h => by
  obtain ⟨A, h0, _, hA, -⟩ := not_back (φ := fun A _ => A = 0) (rest_other (fun _ => 0) id
    (fun _ _ => rfl) (fun _ h => h) (fun _ _ => rfl) fun A K => EUpd.exAll fun b => EUpd.lift fun hb =>
      Persistent.known.drop.trans (EUpd.of_imp fun _ h => ⟨b, sep_lift.mpr ⟨hb, h⟩⟩)) (h _ zero)
  omega

/-- **The kind is needed**: the token names a heap block, and the block is a global. -/
theorem kind_needed : ¬ ∀ (I : FAllocInv) (v : Pair),
    EUpd (ptsFields p v ⋆ restWith onlyAddress I p) (I.grantedAs p 2 Frac.one v) := fun h => by
  obtain ⟨A, -, K, rfl, hK⟩ := not_back (φ := fun _ K => K = .heap) (rest_other id (fun _ => .heap)
    (fun _ h => h) (fun _ _ => by decide) (fun _ _ => rfl) fun A K => EUpd.exAll fun b =>
      EUpd.lift fun hb => (EUpd.of_imp fun _ h => sep_comm h).trans
        (Persistent.knownKind.drop.trans (EUpd.of_imp fun _ h => ⟨b, sep_lift.mpr ⟨hb, h⟩⟩))) (h _ zero)
  exact absurd hK (by decide)

/-! ## Two grants -/

/-- **The fields of one grant and the rest of another are no grant**, in one block too. -/
theorem grants_apart : ¬ ∀ (I : FAllocInv) (v : Pair),
    EUpd (ptsFields p v ⋆ I.fieldsRest Pair 2 Frac.one p') (I.grantedAs p' 2 Frac.one v) := fun h => by
  obtain ⟨A, -, ha⟩ := two_grants
  have hf (q : Ptr) := EUpd.fields_of_grantedAs (I := any) (p := q) (φ := Frac.one) (v := zero) fits
  have h1 := (ha.mono fun _ h => sep_comm h).frame.eupd ((EUpd.frame (hf p)).trans (EUpd.frameL (hf p')))
  obtain ⟨m, r, rF, hh, h2, -⟩ := (h1.mono fun _ h => ac_cast (Q := (ptsFields p zero ⋆
    any.fieldsRest Pair 2 Frac.one p') ⋆ (ptsFields p' zero ⋆ any.fieldsRest Pair 2 Frac.one p)) h
      (by ac_rfl)).eupd (EUpd.frame (h any zero))
  -- both parts own the first byte of the second grant
  obtain ⟨r₁, _, hd, -, hg, r₃, _, -, rfl, ⟨r₅, _, -, rfl, ⟨⟨A₂, S₂, K₂, bs₂, ha₂, hs₂, -, hb₂, hK₂⟩, hk₂⟩, -⟩, -⟩ := h2
  obtain ⟨bs, hsz, A₁, S₁, K₁, f, r₇, _, -, rfl, hr, -⟩ := FAllocInv.granted_of_grantedAs fits hg
  have hsz : bs.size = 8 := hsz
  have hs₂ : bs₂.size = 4 := hs₂
  obtain ⟨c₁, e₁, -⟩ := Owns.region (b := 0) (i := 0) rfl (by omega) r₇ hr
  obtain ⟨c₂, e₂, -⟩ := Owns.region (p := p'.add ((0 : Nat) : Int)) (b := 0) (i := 0) rfl (by omega) r₅
    ⟨⟨ha₂, hK₂, hb₂⟩, hk₂⟩
  have e₁ : r₇.heap (0, 8) = some c₁ := e₁
  have e₂ : r₅.heap (0, 8) = some c₂ := e₂
  rcases hd (0, 8) with e | e
  · simp [e₁] at e
  · simp [e₂] at e

end Zig.GrantLabelsCX

-- Only the standard axioms: no `sorryAx`, no `native_decide` (`Lean.ofReduceBool`).
#print axioms Zig.GrantLabelsCX.address_needed
#print axioms Zig.GrantLabelsCX.kind_needed
#print axioms Zig.GrantLabelsCX.grants_apart
