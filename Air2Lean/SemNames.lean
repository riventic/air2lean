import Air2Lean.Sem
import ZigLean.TagTree

/-!
# Enums and names in certificates

A certificate (`Air2Lean/Certificate.lean`) relates an enum of the generated code to its tag, the
value of the AIR semantics, and the generated name functions (`<E>.isNamed`, `<E>.tagName`,
`errorNameOf`) to the interpreter's (`Value.named`, `tagNameIn`, `errorNameIn`). An exhaustive enum's
facts are one case per constructor. The generated code looks up the tags of an enum that is not
exhaustive in a search tree (`Zig.TagTree`) and numbered errors in the error table: the lemmas here
reduce their agreement with the interpreter's lists to a check of the entries.
-/

namespace Air2Lean.Sem

/-- `Value.named` over a list, which the kernel evaluates. -/
theorem named_int {s : Bool} {w : Nat} {x : BitVec w} {fields : Array (String × Int)} :
    (Value.int s w x).named fields = fields.toList.any fun f => litBV w f.2 == x := by
  simp [Value.named]

/-- An enum's value in the semantics is that of its decoded tag, for a named tag of an exhaustive
enum (`tags`: `dec` inverts `bits` on each). -/
theorem valOk_enum {E : Type} {s : Bool} {w : Nat} {n : String} {tag : TyId}
    {fields : Array (String × Int)} (bits : E → BitVec w) (dec : BitVec w → E)
    (tags : fields.toList.all (fun f => bits (dec (litBV w f.2)) == litBV w f.2) = true) {v : Value}
    (h : (valOk (.int s w) v && valOk (.enum n tag true fields) v) = true) :
    v = .int s w (bits (dec (v.toBV w))) := by
  obtain ⟨hi, he⟩ := Bool.and_eq_true_iff.1 h
  rw [valOk_int hi] at he ⊢
  generalize v.toBV w = x at he ⊢
  simp only [valOk, named_int, Bool.not_true, Bool.false_or, List.any_eq_true, beq_iff_eq] at he
  obtain ⟨f, hf, rfl⟩ := he
  have := beq_iff_eq.1 (List.all_eq_true.1 tags f hf)
  simp only [Value.toBV, dite_true, BitVec.cast_eq, this]

/-- As `valOk_enum`, for an enum that is not exhaustive: it has every tag. -/
theorem valOk_openEnum {E : Type} {s : Bool} {w : Nat} {n : String} {tag : TyId}
    {fields : Array (String × Int)} (bits : E → BitVec w) (dec : BitVec w → E)
    (tags : ∀ x, bits (dec x) = x) {v : Value}
    (h : (valOk (.int s w) v && valOk (.enum n tag false fields) v) = true) :
    v = .int s w (bits (dec (v.toBV w))) := by
  rw [tags]; exact valOk_int (Bool.and_eq_true_iff.1 h).1

/-- The tags of a search tree. -/
def treeTags {α : Type} : Zig.TagTree α → List Int
  | .nil => []
  | .node l t _ r => treeTags l ++ t :: treeTags r

theorem mem_treeTags {α : Type} : ∀ {tr : Zig.TagTree α} {x : Int} {a : α},
    tr.find? x = some a → x ∈ treeTags tr
  | .nil, _, _, h => by simp [Zig.TagTree.find?] at h
  | .node l t b r, x, a, h => by
    simp only [treeTags, List.mem_append, List.mem_cons]
    simp only [Zig.TagTree.find?] at h
    split at h
    · exact .inl (mem_treeTags h)
    · exact .inr (.inr (mem_treeTags h))
    · next h1 h2 =>
      have n1 : ¬ x < t := fun hl => by simp [Zig.TagTree.lt_iff.mpr hl] at h1
      have n2 : ¬ t < x := fun hl => by simp [Zig.TagTree.lt_iff.mpr hl] at h2
      exact .inr (.inl (by omega))

theorem val_inj {s : Bool} {w : Nat} {a b : BitVec w} (h : Zig.val s a = Zig.val s b) : a = b := by
  cases s
  · exact BitVec.eq_of_toNat_eq (Int.ofNat.inj h)
  · exact BitVec.eq_of_toInt_eq h

/-- `is_named_enum_value` by a search tree of the tags, when the tree and `fields` have the same. -/
theorem named_tree {α : Type} {s : Bool} {w : Nat} {fields : Array (String × Int)} (tr : Zig.TagTree α)
    (found : fields.toList.all (fun f => (tr.find? (Zig.val s (litBV w f.2))).isSome) = true)
    (only : (treeTags tr).all (fun t => fields.toList.any fun f => Zig.val s (litBV w f.2) == t) = true)
    (x : BitVec w) : (Value.int s w x).named fields = (tr.find? (Zig.val s x)).isSome := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    simp only [named_int, List.any_eq_true, beq_iff_eq] at h
    obtain ⟨f, hf, rfl⟩ := h
    exact List.all_eq_true.1 found f hf
  · intro h
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h
    have := List.all_eq_true.1 only _ (mem_treeTags ha)
    simp only [List.any_eq_true, beq_iff_eq] at this
    obtain ⟨f, hf, h⟩ := this
    simp only [named_int, List.any_eq_true, beq_iff_eq]
    exact ⟨f, hf, val_inj h⟩

/-- The entries of a search tree of names, against the fields' names from the block `first` on: each
field's tag finds its name. -/
def namesFound (w : Nat) (tr : Zig.TagTree Zig.Slice) : Nat → List (String × Int) → Bool
  | _, [] => true
  | first, f :: fields =>
    tr.find? (Zig.val false (litBV w f.2)) == some (nameSlice first f.1) && namesFound w tr (first + 1) fields

/-- `@tagName` by a search tree of the names, when the tree and `fields` have the same. -/
theorem tagNameIn_tree {w : Nat} {first : Nat} {fields : List (String × Int)}
    (tr : Zig.TagTree Zig.Slice) (found : namesFound w tr first fields = true)
    (only : (treeTags tr).all (fun t => fields.any fun f => Zig.val false (litBV w f.2) == t) = true)
    (x : BitVec w) :
    tagNameIn first fields x = Value.slice <$> (match tr.find? (Zig.val false x) with
      | some s => pure s
      | none => throw .illegal : Zig.Result Zig.Slice) := by
  have hit : ∀ (l : List (String × Int)) (k : Nat), namesFound w tr k l = true →
      (∃ s, tagNameIn k l x = pure (.slice s) ∧ tr.find? (Zig.val false x) = some s) ∨
        (tagNameIn k l x = throw .illegal ∧ ∀ f ∈ l, litBV w f.2 ≠ x) := by
    intro l
    induction l with
    | nil => intro k _; exact .inr ⟨rfl, by simp⟩
    | cons f l ih =>
      intro k h
      obtain ⟨hf, hl⟩ := Bool.and_eq_true_iff.1 h
      by_cases e : litBV w f.2 = x
      · subst e
        exact .inl ⟨_, by simp [tagNameIn], beq_iff_eq.1 hf⟩
      · rcases ih (k + 1) hl with ⟨s, h1, h2⟩ | ⟨h1, h2⟩
        · exact .inl ⟨s, by simp [tagNameIn, e, h1], h2⟩
        · refine .inr ⟨by simp [tagNameIn, e, h1], ?_⟩
          intro g hg
          rcases List.mem_cons.1 hg with rfl | hg
          · exact e
          · exact h2 g hg
  rcases hit fields first found with ⟨s, h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]; rfl
  · rw [h1]
    cases hx : tr.find? (Zig.val false x) with
    | none => rfl
    | some a =>
      have := List.all_eq_true.1 only _ (mem_treeTags hx)
      simp only [List.any_eq_true, beq_iff_eq] at this
      obtain ⟨f, hf, h⟩ := this
      exact absurd (val_inj h) (h2 f hf)

/-- `@errorName` by the position of the error in the error table, whose names are the blocks from
`first` on. -/
theorem errorNameIn_idxOf (e : Zig.ErrName) (table : Array Zig.ErrName) (first : Nat) :
    errorNameIn (table.toList.zipIdx first) e = Value.slice <$> (match table.idxOf? e with
      | some k => pure (nameSlice (first + k) e)
      | none => throw .unspecified : Zig.Result Zig.Slice) := by
  rcases table with ⟨table⟩
  rw [List.idxOf?_toArray]
  induction table generalizing first with
  | nil => rfl
  | cons n table ih =>
    simp only [List.zipIdx_cons, errorNameIn, List.idxOf?_cons, beq_iff_eq]
    by_cases h : e = n
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h), ih (first + 1)]
      cases table.idxOf? e with
      | none => rfl
      | some k => simp [Nat.add_assoc, Nat.add_comm 1 k]

end Air2Lean.Sem
