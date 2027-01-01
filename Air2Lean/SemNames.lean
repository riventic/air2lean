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

/-- The tags of a search tree with their values. -/
def treeEntries {α : Type} : Zig.TagTree α → List (Int × α)
  | .nil => []
  | .node l t b r => treeEntries l ++ (t, b) :: treeEntries r

/-- The tags of a search tree. -/
def treeTags {α : Type} (tr : Zig.TagTree α) : List Int := (treeEntries tr).map (·.1)

theorem mem_treeEntries {α : Type} : ∀ {tr : Zig.TagTree α} {x : Int} {a : α},
    tr.find? x = some a → (x, a) ∈ treeEntries tr
  | .nil, _, _, h => by simp [Zig.TagTree.find?] at h
  | .node l t b r, x, a, h => by
    simp only [treeEntries, List.mem_append, List.mem_cons]
    simp only [Zig.TagTree.find?] at h
    split at h
    · exact .inl (mem_treeEntries h)
    · exact .inr (.inr (mem_treeEntries h))
    · next h1 h2 =>
      have n1 : ¬ x < t := fun hl => by simp [Zig.TagTree.lt_iff.mpr hl] at h1
      have n2 : ¬ t < x := fun hl => by simp [Zig.TagTree.lt_iff.mpr hl] at h2
      cases h
      exact .inr (.inl (by rw [show x = t by omega]))

theorem mem_treeTags {α : Type} {tr : Zig.TagTree α} {x : Int} {a : α} (h : tr.find? x = some a) :
    x ∈ treeTags tr := List.mem_map.2 ⟨_, mem_treeEntries h, rfl⟩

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

/-- The entries of a search tree of names, slices by `g`, against the fields' names from the block `first` on: each
field's tag finds its name. -/
def namesFound {α : Type} (g : α → Zig.Slice) (w : Nat) (tr : Zig.TagTree α) : Nat → List (String × Int) → Bool
  | _, [] => true
  | first, f :: fields =>
    (tr.find? (Zig.val false (litBV w f.2))).map g == some (nameSlice first f.1) && namesFound g w tr (first + 1) fields

/-- `@tagName` by a search tree of the names, when the tree and `fields` have the same. The tree has the slices of the
target: `g` is `wideSlice` at 32-bit pointers. A certificate uses the two instances below, as the `match` of its
generated function is one on an option of that slice type. -/
theorem tagNameIn_treeOf {α : Type} (g : α → Zig.Slice) {w : Nat} {first : Nat} {fields : List (String × Int)}
    (tr : Zig.TagTree α) (found : namesFound g w tr first fields = true)
    (only : (treeTags tr).all (fun t => fields.any fun f => Zig.val false (litBV w f.2) == t) = true)
    (x : BitVec w) :
    tagNameIn first fields x = (fun s => Value.slice (g s)) <$> (match tr.find? (Zig.val false x) with
      | some s => pure s
      | none => throw .illegal : Zig.Result α) := by
  have hit : ∀ (l : List (String × Int)) (k : Nat), namesFound g w tr k l = true →
      (∃ s, tagNameIn k l x = pure (.slice (g s)) ∧ tr.find? (Zig.val false x) = some s) ∨
        (tagNameIn k l x = throw .illegal ∧ ∀ f ∈ l, litBV w f.2 ≠ x) := by
    intro l
    induction l with
    | nil => intro k _; exact .inr ⟨rfl, by simp⟩
    | cons f l ih =>
      intro k h
      obtain ⟨hf, hl⟩ := Bool.and_eq_true_iff.1 h
      by_cases e : litBV w f.2 = x
      · subst e
        obtain ⟨s, hs, hn⟩ := Option.map_eq_some_iff.1 (beq_iff_eq.1 hf)
        exact .inl ⟨s, by simp [tagNameIn, hn], hs⟩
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

/-- `tagNameIn_treeOf` at 64-bit pointers. -/
theorem tagNameIn_tree {w : Nat} {first : Nat} {fields : List (String × Int)}
    (tr : Zig.TagTree Zig.Slice) (found : namesFound id w tr first fields = true)
    (only : (treeTags tr).all (fun t => fields.any fun f => Zig.val false (litBV w f.2) == t) = true)
    (x : BitVec w) :
    tagNameIn first fields x = Value.slice <$> (match tr.find? (Zig.val false x) with
      | some s => pure s
      | none => throw .illegal : Zig.Result Zig.Slice) := by
  rw [tagNameIn_treeOf id tr found only x]
  cases tr.find? (Zig.val false x) <;> rfl

/-- `tagNameIn_treeOf` at 32-bit pointers. -/
theorem tagNameIn_tree32 {w : Nat} {first : Nat} {fields : List (String × Int)}
    (tr : Zig.TagTree Zig.Slice32) (found : namesFound wideSlice w tr first fields = true)
    (only : (treeTags tr).all (fun t => fields.any fun f => Zig.val false (litBV w f.2) == t) = true)
    (x : BitVec w) :
    tagNameIn first fields x = (fun s => Value.slice (wideSlice s)) <$> (match tr.find? (Zig.val false x) with
      | some s => pure s
      | none => throw .illegal : Zig.Result Zig.Slice32) := by
  rw [tagNameIn_treeOf wideSlice tr found only x]
  cases tr.find? (Zig.val false x) <;> rfl

/-! ## Comparisons and conversions of enums -/

/-- Two values of an enum are equal when their tags are. -/
theorem beq_bits {E : Type} [DecidableEq E] {w : Nat} {bits : E → BitVec w} {dec : BitVec w → E}
    (h : ∀ e, dec (bits e) = e) (a b : E) : (a == b) = (bits a == bits b) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq]
  exact ⟨congrArg _, fun q => by rw [← h a, ← h b, q]⟩

/-- `@enumFromInt` to an exhaustive enum: the generated search in its tags `tr`, when `tr` and `fields` have
the same. -/
theorem enumCast_tree {E : Type} {f : Func} {t tag : TyId} {n : String} {fields : Array (String × Int)}
    {s : Bool} {w : Nat} {bits : E → BitVec w} {tr : Zig.TagTree E}
    (ht : f.types[t]? = some (.enum n tag true fields)) (hg : f.types[tag]? = some (.int s w))
    (found : fields.toList.all (fun p => (tr.find? p.2).isSome) = true)
    (only : (treeEntries tr).all (fun p => bits p.2 == litBV w p.1 && fields.toList.any (·.2 == p.1)) = true)
    (safe : Bool) (v : Int) :
    enumCast f t safe v = (fun e => Value.int s w (bits e)) <$> Zig.enumOf (tr.find? v) safe := by
  simp only [enumCast, enumTag?, intTy?, tyOf, ht, hg, Option.getD_some, ite_true, ← Array.any_toList]
  cases hv : tr.find? v with
  | none =>
    have : fields.toList.any (fun p => p.2 == v) = false := by
      rw [Bool.eq_false_iff]
      intro h
      obtain ⟨p, hp, h⟩ := List.any_eq_true.1 h
      have := List.all_eq_true.1 found p hp
      rw [beq_iff_eq.1 h, hv] at this
      cases this
    rw [this]; rfl
  | some a =>
    have := List.all_eq_true.1 only _ (mem_treeEntries hv)
    obtain ⟨hb, ha⟩ := Bool.and_eq_true_iff.1 this
    rw [ha, ← beq_iff_eq.1 hb]; rfl

/-- The least and the greatest value of an integer type. -/
def intRange (s : Bool) (w : Nat) : Int × Int := if s then (-(2 ^ (w - 1)), 2 ^ (w - 1) - 1) else (0, 2 ^ w - 1)

theorem val_litBV_iff {s : Bool} {w : Nat} (hw : s = false ∨ 0 < w) (v : Int) :
    Zig.val s (litBV w v) = v ↔ (intRange s w).1 ≤ v ∧ v ≤ (intRange s w).2 := by
  rw [litBV_eq_ofInt]
  cases s with
  | false =>
    have hp : (0 : Int) < 2 ^ w := Int.pow_pos (by decide)
    have : Zig.val false (BitVec.ofInt w v) = v % 2 ^ w := by
      have h0 := Int.emod_nonneg v (Int.ne_of_gt hp)
      simp only [Zig.val, BitVec.toNat_ofInt, Int.natCast_pow, Int.cast_ofNat_Int, Bool.false_eq_true, ite_false]
      exact Int.toNat_of_nonneg h0
    simp only [this, intRange, Bool.false_eq_true, ite_false]
    constructor
    · intro h
      have h0 := Int.emod_nonneg v (Int.ne_of_gt hp)
      have h1 := Int.emod_lt_of_pos v hp
      omega
    · intro h; exact Int.emod_eq_of_lt h.1 (by omega)
  | true =>
    have hw : 0 < w := by simpa using hw
    simp only [intRange, ite_true, Zig.val]
    constructor
    · intro h
      have h0 := BitVec.le_toInt (BitVec.ofInt w v)
      have h1 := BitVec.toInt_lt (x := BitVec.ofInt w v)
      rw [h] at h0 h1
      omega
    · intro h; exact BitVec.toInt_ofInt_eq_self hw h.1 (by omega)

/-- `@enumFromInt` to an enum that is not exhaustive: every integer in the range of the tag type. -/
theorem enumCast_open {E : Type} {f : Func} {t tag : TyId} {n : String} {fields : Array (String × Int)}
    {s : Bool} {w : Nat} {bits : E → BitVec w} {dec : BitVec w → E} {ofInt : Int → Option E} {lo hi : Int}
    (ht : f.types[t]? = some (.enum n tag false fields)) (hg : f.types[tag]? = some (.int s w))
    (hb : ∀ b, bits (dec b) = b)
    (hof : ∀ v, ofInt v = if lo ≤ v ∧ v ≤ hi then some (dec (BitVec.ofInt w v)) else none)
    (hr : (lo, hi) = intRange s w ∧ (s = false ∨ 0 < w)) (safe : Bool) (v : Int) :
    enumCast f t safe v = (fun e => Value.int s w (bits e)) <$> Zig.enumOf (ofInt v) safe := by
  obtain ⟨hr, hw⟩ := hr
  have hi := val_litBV_iff hw v
  rw [← hr] at hi
  simp only [enumCast, enumTag?, intTy?, tyOf, ht, hg, Option.getD_some, Bool.false_eq_true, ite_false, beq_iff_eq, hof]
  by_cases h : Zig.val s (litBV w v) = v
  · rw [ite_eq_left h, ite_eq_left (hi.1 h), litBV_eq_ofInt]
    exact congrArg (fun b => (pure (Value.int s w b) : Zig.Result Value)) (hb _).symm
  · rw [ite_eq_right h, ite_eq_right (mt hi.2 h)]; rfl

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

/-- `errorNameIn_idxOf` at 32-bit pointers, where the length of each name is a `u32`. -/
theorem errorNameIn_idxOf32 (e : Zig.ErrName) (table : Array Zig.ErrName) (first : Nat)
    (h : table.toList.all (fun n => decide (n.utf8ByteSize < 2 ^ 32)) = true) :
    errorNameIn (table.toList.zipIdx first) e = (fun s => Value.slice (wideSlice s)) <$> (match table.idxOf? e with
      | some k => pure ⟨⟨some (first + k), 0⟩, BitVec.ofNat 32 e.utf8ByteSize⟩
      | none => throw .unspecified : Zig.Result Zig.Slice32) := by
  rw [errorNameIn_idxOf]
  by_cases hs : e.utf8ByteSize < 2 ^ 32
  · cases table.idxOf? e with
    | none => rfl
    | some k =>
      have : BitVec.ofNat 64 e.utf8ByteSize = (BitVec.ofNat 32 e.utf8ByteSize).setWidth 64 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs]
      simp only [map_pure, wideSlice, nameSlice, this]
  · have : table.idxOf? e = none := Array.idxOf?_eq_none_iff.2 fun hm =>
      hs (of_decide_eq_true (List.all_eq_true.1 h e (Array.mem_toList_iff.2 hm)))
    rw [this]; rfl

end Air2Lean.Sem
