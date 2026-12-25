import ZigLean.Sep.Core.Strength
import Proofs.Lists.Alloc

/-!
Strength log of `Proofs/Lists` (`ZigLean/Sep/Core/Strength.lean`; deleted with the legacy logic):
each migrated triple gives back a legacy total triple on every `Mem.FSeqPlain` memory (no stack
budget, which the legacy logic does not have).

The list is stated over the nodes' fields (`Lists.Linked.node`, with `X := fun _ => emp` here).
Precondition delta to the legacy `Lists.list` (the deleted `Proofs/Lists/Sep.lean` and
`Proofs/Lists/Cost.lean`): its node owned the whole 16-byte block of
the `std` heap model and pinned the block's size and kind (`.heap`) in every byte. The full-state
cells do not pin the block's size (size-free cells, block extents), and the `std` heap model is
retired (`docs/alloc-spec.md`, §Retired claims); the rest of a node's allocation is the node's `X`
(the allocator's grant), so the full-state statement holds for every owner of the nodes, and the
legacy statement below is the one over the fields.

Second part (`Offsets`): the statements over the struct atom `ptsFields` (P09, 2026-12) give back
the full-state statements that named the fields' offsets by hand, for the layout of this
translation (`next` at 0, `val` at 8, four bytes of padding at 12).

`push` and `freeAll` have no example here. Their legacy statements (`Lists.push_spec`,
`Lists.freeAll_spec`) are about the `std` translation (`Proofs/Lists/Gen.lean`) and its
hand-written heap `create`/`destroy`; their replacements `Lists.Alloc.push_spec` and
`Lists.Alloc.freeAll_spec` are about the open translation (`Proofs/Lists/Open.lean`) for every
allocator meeting `CAllocSpec`, a different program, so no strength lemma derives one from the
other (`docs/alloc-spec.md`, §Retired claims, rows `Lists.push_spec` and `Lists.freeAll_spec`).

The full-state loops run in the plain mode (`FTotalTriple.toTotal_on_plain`). Each statement is
the legacy `TotalTripleIn Mem.FSeqPlain P c Q` (`ZigLean/Sep/Total.lean`) with
its definition unfolded, word for word, so the log does not use the legacy layer.
-/

open Zig Zig.FAssn Zig.Assn Lists.Open Lists.Linked

namespace StrengthLog.ProofsLists

/-! ## The node by its offsets -/

/-- A node as its specification stated it by hand before `ptsFields`. -/
abbrev offsetNode (X : Ptr → FAssn) (p : Ptr) (v : BitVec 32) (q : Option Ptr) : FAssn :=
  up (pts p 8 q) ⋆ (up (pts (p.add 8) 4 v) ⋆ X p)

/-- In this translation's layout the node is that. -/
theorem node_eq (X : Ptr → FAssn) : node X = offsetNode X := by
  funext p v q
  show ((up (pts (p.add 8) 4 v) ⋆ up (pts (p.add 0) 8 q)) ⋆ X p) =
    (up (pts p 8 q) ⋆ (up (pts (p.add 8) 4 v) ⋆ X p))
  rw [Ptr.add_zero]
  ac_rfl

/-- The list of fields as a legacy assertion. -/
def plist : Option Ptr → List (BitVec 32) → Assn
  | hd, [] => ⌜hd = none⌝ ∗ Assn.emp
  | hd, v :: vs => Assn.ex fun p => Assn.ex fun q =>
      ⌜hd = some p⌝ ∗ ((pts p 8 q ∗ (pts (p.add 8) 4 v ∗ Assn.emp)) ∗ plist q vs)

theorem up_plist_offsets : ∀ (hd : Option Ptr) (xs : List (BitVec 32)) (r : Res),
    up (plist hd xs) r ↔ listSeg (offsetNode fun _ => emp) hd none xs r
  | _, [], _ => by simp only [plist, listSeg]; rw [up_lift, up_emp]; rfl
  | hd, v :: vs, r => by
    simp only [plist, listSeg, up_ex, FAssn.ex]
    refine exists_congr fun p => exists_congr fun q => ?_
    rw [up_lift, Zig.sep_lift]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩
    · refine sep_mono (fun _ h => ?_) (fun r' h => (up_plist_offsets q vs r').mp h) (up_sep h)
      exact sep_mono_right (fun _ h => sep_mono_right (fun _ h => up_emp.mp h) (up_sep h)) (up_sep h)
    · refine sep_up (sep_mono (fun _ h => ?_) (fun r' h => (up_plist_offsets q vs r').mpr h) h)
      exact sep_up (sep_mono_right (fun _ h => sep_up (sep_mono_right (fun _ h => up_emp.mpr h) h)) h)

theorem up_plist (hd : Option Ptr) (xs : List (BitVec 32)) (r : Res) :
    up (plist hd xs) r ↔ list (fun _ => emp) hd xs r := by
  rw [list, lseg, node_eq]; exact up_plist_offsets hd xs r

theorem plist_sizeFree : ∀ (hd : Option Ptr) (xs : List (BitVec 32)),
    SizeFree (fun _ => none) (plist hd xs)
  | _, [] => SizeFree.sep SizeFree.lift SizeFree.emp
  | _, _ :: vs => SizeFree.ex fun _ => SizeFree.ex fun q => SizeFree.sep SizeFree.lift
      (SizeFree.sep (SizeFree.sep (SizeFree.pts _ _ _) (SizeFree.sep (SizeFree.pts _ _ _) SizeFree.emp))
        (plist_sizeFree q vs))

/-- `Lists.reverse_total` (legacy, over the fields). -/
example (hd : Option Ptr) (xs : List (BitVec 32)) :
    ∀ m hP hF, Heap.Disjoint hP hF → m.heap = hP ∪ hF → plist hd xs hP → m.Seq → m.FSeqPlain →
      ∃ v m' hQ, (reverse hd).run m = pure (v, m') ∧ Heap.Disjoint hQ hF ∧
        m'.heap = hQ ∪ hF ∧ plist v xs.reverse hQ ∧ m'.Seq :=
  FTotalTriple.toTotal_on_plain
    (((reverse_total hd xs).pre fun _ h => sep_mono_left (fun r h => (up_plist hd xs r).mp h) h).post
      fun r _ h => sep_mono_left (fun r' h => (up_plist r xs.reverse r').mpr h) h)
    fun r => plist_sizeFree r xs.reverse

/-- `Lists.sum_total` (legacy, from the deleted legacy `Proofs/Lists/Bounded.lean`, over the
fields). -/
example (hd : Option Ptr) (xs : List (BitVec 32)) (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) :
    ∀ m hP hF, Heap.Disjoint hP hF → m.heap = hP ∪ hF → plist hd xs hP → m.Seq → m.FSeqPlain →
      ∃ v m' hQ, (sum hd).run m = pure (v, m') ∧ Heap.Disjoint hQ hF ∧ m'.heap = hQ ∪ hF ∧
        (⌜v = BitVec.ofNat 64 (xs.map BitVec.toNat).sum⌝ ∗ plist hd xs) hQ ∧ m'.Seq :=
  FTotalTriple.toTotal_on_plain
    (((sum_total hd xs htot).pre fun _ h => sep_mono_left (fun r h => (up_plist hd xs r).mp h) h).post
      fun _ _ h => by
        obtain ⟨hv, h⟩ := Zig.sep_lift.mp h
        exact sep_mono_left (fun r h => up_lift.mpr ⟨hv, (up_plist hd xs r).mpr h⟩) h)
    fun _ => SizeFree.sep SizeFree.lift (plist_sizeFree hd xs)

/-! ## The statements by offsets (`Offsets`) -/

namespace Offsets
open Lists.Alloc

/-- The list over the node by its offsets. -/
abbrev offsetList (X : Ptr → FAssn) (hd : Option Ptr) (xs : List (BitVec 32)) : FAssn :=
  listSeg (offsetNode X) hd none xs

/-- `Lists.Linked.reverse_thread`, by offsets. -/
example (X : Ptr → FAssn) (hd : Option Ptr) (xs : List (BitVec 32)) :
    FTTotalTriple (offsetList X hd xs ⋆ plain) (reverse hd)
      (fun r => offsetList X r xs.reverse ⋆ plain) := by
  have h := reverse_thread (X := X) hd xs
  simp only [Lists.Linked.list, lseg, node_eq] at h
  exact h

/-- `Lists.Linked.sum_total`, by offsets. -/
example (X : Ptr → FAssn) (hd : Option Ptr) (xs : List (BitVec 32))
    (htot : (xs.map BitVec.toNat).sum < 2 ^ 64) :
    FTotalTriple (offsetList X hd xs ⋆ plain) (sum hd)
      (fun r => ⟪r = BitVec.ofNat 64 (xs.map BitVec.toNat).sum⟫ ⋆ (offsetList X hd xs ⋆ plain)) := by
  have h := sum_total (X := X) hd xs htot
  simp only [Lists.Linked.list, lseg, node_eq] at h
  exact h

variable {I : FAllocInv} {φ : Frac} {p : Ptr}

/-- The rest of a node's grant as its specification stated it by hand: the padding at offset 12,
the allocator's token, and the extent share and claim. -/
def offsetRest (I : FAllocInv) (φ : Frac) (p : Ptr) : FAssn :=
  FAssn.ex fun A => FAssn.ex fun S => FAssn.ex fun K => FAssn.ex fun q => FAssn.ex fun pad : Array Byte =>
    ⟪pad.size = 4⟫ ⋆ (up (regionIn (p.add 12) A S K 4 pad) ⋆ (I.tok p 16 3 A S K q φ ⋆
      (pshare p q (p.off.toNat + 16) I.tag ⋆ pclaim p p.off.toNat (p.off.toNat + 16) I.tag)))

/-- The bytes of `Node` in no field are those from 12 to 15. -/
theorem gap_eq (i : Nat) :
    (decide (i < Enc.size Node) && !inRanges (Enc.IsRecord.parts (T := Node)).ranges i) =
      inRanges [(12, 4)] i := by
  show (decide (i < 16) && !inRanges [(8, 4), (0, 8)] i) = inRanges [(12, 4)] i
  rw [Bool.eq_iff_iff]; simp [inRanges]; omega

/-- The rest of a node's grant gives the rest by offsets (which does not keep the labels of the
block as knowledge). -/
theorem offsetRest_of : EUpd (nodeRest I φ p) (offsetRest I φ p) := by
  refine EUpd.exAll fun A => EUpd.exAll fun S => EUpd.exAll fun K => EUpd.exAll fun q =>
    Persistent.blockLabels.drop.trans (EUpd.of_imp fun r h => ?_)
  obtain ⟨r₁, r₂, hd, rfl, ⟨⟨ha, hK, f, hc⟩, hk⟩, h2⟩ := h
  obtain ⟨-, -, h0, -⟩ := id hc
  refine ⟨A, S, K, q, bytesFrom f 12 4, sep_lift.mpr ⟨bytesFrom_size, r₁, r₂, hd, rfl, ⟨⟨?_, hK,
    (bytesAt_iff_bytesOn h0).mpr (bytesOn_congr (fun _ _ => rfl) gap_eq hc)⟩, hk⟩, h2⟩⟩
  have : (p.add 12).off.toNat = p.off.toNat + 12 := by simp [Ptr.add]; omega
  rw [this]
  have : (A + p.off.toNat) % 8 = 0 := ha
  omega

/-- The padding gives the labels of the block. -/
theorem labels_of_offsetRest : EUpd (offsetRest I φ p) (FAssn.ex fun A => FAssn.ex fun S =>
    FAssn.ex fun K => FAssn.ex fun q => FAssn.ex fun pad : Array Byte => ⟪pad.size = 4⟫ ⋆
      ((blockLabels p 16 A K ⋆ up (regionIn (p.add 12) A S K 4 pad)) ⋆ (I.tok p 16 3 A S K q φ ⋆
        (pshare p q (p.off.toNat + 16) I.tag ⋆ pclaim p p.off.toNat (p.off.toNat + 16) I.tag)))) :=
  EUpd.exAll fun A => EUpd.exAll fun S => EUpd.exAll fun K => EUpd.exAll fun q =>
    EUpd.exAll fun pad => EUpd.lift fun hpad => (EUpd.frame EUpd.blockLabels_intro).trans
      (EUpd.of_imp fun _ h => ⟨A, S, K, q, pad, sep_lift.mpr ⟨hpad, by rw [hpad] at h; exact h⟩⟩)

/-- A node by its offsets is a node (an update in the memory: `next` gives the alignment). -/
theorem node_of_offsets (v : BitVec 32) (q : Option Ptr) :
    EUpd (offsetNode (offsetRest I φ) p v q) (Lists.Alloc.node I φ p v q) := by
  refine (EUpd.frameL (EUpd.frameL labels_of_offsetRest)).trans ?_
  show EUpd _ (node (nodeRest I φ) p v q)
  rw [node_eq]
  intro m r rF hh h _
  obtain ⟨r₁, r₂, hd, rfl, ⟨⟨A₁, S₁, K₁, bs, ha, hs, hv, hbs, hK₁⟩, hk₁⟩, r₃, r₄, hd', rfl, h3,
    A, S, K, q', pad, h4⟩ := h
  obtain ⟨hpad, _, r₆, hd'', rfl, ⟨r₇, r₈, hd₃, rfl, hL, ⟨ha', hK, hb⟩, hk⟩, h6⟩ := sep_lift.mp h4
  obtain ⟨b, hpb, h0, -⟩ := id hbs
  have hn : 0 < bs.size := by rw [hs]; decide
  obtain ⟨-, rfl, -⟩ : True ∧ A₁ = A ∧ True := by
    have hw : ((up (regionIn p A₁ S₁ K₁ 8 bs) ⋆ up (regionIn (p.add 12) A S K 4 pad)) ⋆
        (up (pts (p.add 8) 4 v) ⋆ blockLabels p 16 A K ⋆ (I.tok p 16 3 A S K q' φ ⋆
          (pshare p q' (p.off.toNat + 16) I.tag ⋆ pclaim p p.off.toNat (p.off.toNat + 16) I.tag)))) _ :=
      ac_cast (P := up (regionIn p A₁ S₁ K₁ 8 bs) ⋆ (up (pts (p.add 8) 4 v) ⋆
          ((blockLabels p 16 A K ⋆ up (regionIn (p.add 12) A S K 4 pad)) ⋆ (I.tok p 16 3 A S K q' φ ⋆
            (pshare p q' (p.off.toNat + 16) I.tag ⋆ pclaim p p.off.toNat (p.off.toNat + 16) I.tag)))))
        ⟨r₁, _, hd, rfl, ⟨⟨ha, hK₁, hbs⟩, hk₁⟩, r₃, _, hd', rfl, h3, _, r₆, hd'', rfl,
          ⟨r₇, r₈, hd₃, rfl, hL, ⟨ha', hK, hb⟩, hk⟩, h6⟩
        (by ac_rfl)
    obtain ⟨_, _, hl⟩ := (MemFacts.eupd (Zig.Auto.facts_regions_labels (p := p) (q := p.add 12)
      (a := 8) (a' := 4) (S := S₁) (S' := S) hpb hpb hn (by omega))).frame m _ rF hh hw ‹_›
    exact ⟨trivial, (Zig.sep_lift.mp (Zig.sep_assoc hl)).1.1, trivial⟩
  refine ⟨_, hh, r₁, _, hd, rfl, ⟨⟨A₁, S₁, K₁, bs, ha, hs, hv, hbs, hK₁⟩, hk₁⟩, r₃, _, hd', rfl, h3,
    A₁, S, K, q', sep_assoc ⟨_, r₆, hd'', rfl,
      ⟨r₇, r₈, hd₃, rfl, hL, ⟨ha, hK, fun i => pad[i - 12]!, ?_⟩, hk⟩, h6⟩⟩
  refine bytesOn_congr (fun _ _ => rfl) (fun i => (gap_eq i).symm) ((bytesAt_iff_bytesOn h0).mp ?_)
  rwa [show bytesFrom (fun i => pad[i - 12]!) 12 4 = pad from
    Array.ext (by simp [hpad]) fun i h1 h2 => by simp [bytesFrom, h2]]

/-! The size and the alignment of the node's grant, which the statements took from numerals before
they named the type (P09, `Enc.size Node` and `Enc.log2Align Node`): for this translation's `Node`
each statement is the one with the numerals, by definition. -/

/-- The request for a node that the allocator must be able to meet: the premise of `create`, `push`
and their clients. -/
example : I.fits (Enc.size Node) (Enc.log2Align Node) ↔ I.fits (16 : BitVec 64).toNat 3 := Iff.rfl

/-- The rest of a node's grant. -/
example : nodeRest I φ p = I.fieldsRest Node 3 φ p := rfl

/-- The grant that `push` wrote, with the node's value by its two fields. -/
example (next : Option Ptr) (v : BitVec 32) : pushResult I φ next v =
    pushedOr (I.grantedAs · 3 φ ({ val := v, next := next } : Node)) I φ := rfl

/-- The result of `create`. -/
example : I.allocResult (Enc.log2Align Node) (Enc.size Node) φ = I.allocResult 3 16 φ := rfl

/-- The grant that `destroy` takes. -/
example (bs : Array Byte) : (bs.size = Enc.size Node ↔ bs.size = 16) ∧
    I.granted p (Enc.log2Align Node) φ bs = I.granted p 3 φ bs := ⟨Iff.rfl, rfl⟩

variable [Ext] (ctx vtp : Ptr) (fns : VTableFns) (e : AllocEnv Tgt)

/-- `Lists.Alloc.push_spec`, by offsets. -/
example (next : Option Ptr) (v : BitVec 32) (hfit : I.fits (16 : BitVec 64).toNat 3)
    (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (I.fee φ ⋆ vtR vtp fns.toList) ⋆ plain) (push ⟨ctx, vtp⟩ next v)
      (fun r => I.own ⋆ ((match r with
        | .ok p => offsetNode (offsetRest I φ) p v next
        | .error e => ⟪e = "OutOfMemory"⟫ ⋆ I.fee φ) ⋆ vtR vtp fns.toList) ⋆ plain) :=
  (push_spec ctx vtp fns I e φ next v hfit h).eupd_post fun r =>
    EUpd.frameL (EUpd.frame (EUpd.frame (by
      match r with
      | .error _ => exact EUpd.of_imp fun _ h => h
      | .ok p =>
        show EUpd (node (nodeRest I φ) p v next) _
        rw [node_eq]
        exact EUpd.frameL (EUpd.frameL offsetRest_of))))

/-- `Lists.Alloc.freeAll_spec`, by offsets. -/
example (hd : Option Ptr) (xs : List (BitVec 32)) (h : CAllocSpec (CVTable.env (env e) fns) ctx I) :
    CTriple (I.own ⋆ (offsetList (offsetRest I φ) hd xs ⋆ vtR vtp fns.toList) ⋆ plain)
      (freeAll ⟨ctx, vtp⟩ hd)
      (fun _ => I.own ⋆ (fees I φ xs.length ⋆ vtR vtp fns.toList) ⋆ plain) :=
  CTriple.eupd (EUpd.frameL (EUpd.frame (EUpd.frame (listSeg_mono fun _ v q => node_of_offsets v q))))
    (freeAll_spec ctx vtp fns I e φ hd xs h)

end Offsets

end StrengthLog.ProofsLists
