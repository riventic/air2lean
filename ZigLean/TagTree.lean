/-!
# An enum's named tags as a search tree

Generated code names an enum's values by their tags through one `Zig.TagTree` per enum (its
`ofInt?` and `isNamed`, a non-exhaustive enum's `tagName`; `Air2Lean/Emit.lean`, `tagTreeText`).
The translator emits the tree balanced over the sorted tags, so the term's depth, its
elaboration and a lookup are logarithmic in the number of names, for every enum: every size, tag
width and signedness, dense, sparse or unordered tags (`docs/generated-code.md` §Enums and
unions). Proofs read a tree only through the lemmas below (`fsym`'s enum cases,
`ZigLean/Sep/Full/Auto.lean`), never through its shape.
-/

namespace Zig

/-- A search tree of an enum's named tags: `node l t a r` names `a` at the tag `t`, `l` holds the
smaller tags and `r` the larger. -/
inductive TagTree (α : Type) where
  | nil
  | node (l : TagTree α) (t : Int) (a : α) (r : TagTree α)

namespace TagTree

/-- `x < t` on the integers' constructors, by `Nat.blt`: on literals it evaluates in constant
depth (`whnf` and the kernel fold `Nat.blt`), where `Int.decLt` reduces a subtraction whose
`Nat.sub` can unfold once per unit of the tag (Lean's maximum recursion depth at tags of a few
hundred). -/
def lt : Int → Int → Bool
  | .ofNat a, .ofNat b => Nat.blt a b
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => true
  | .negSucc a, .negSucc b => Nat.blt b a

theorem lt_iff {x t : Int} : lt x t = true ↔ x < t := by
  cases x <;> cases t <;> simp [lt, Nat.blt_eq, Int.negSucc_eq] <;> omega

/-- What the tree names at the tag `x`, if anything. -/
def find? {α : Type} : TagTree α → Int → Option α
  | .nil, _ => none
  | .node l t a r, x =>
    match lt x t, lt t x with
    | true, _ => l.find? x
    | false, true => r.find? x
    | false, false => some a

/-- Each node's tag is `tag` of what it names (checked by one evaluation per tree). -/
def tagged {α : Type} (tag : α → Int) : TagTree α → Bool
  | .nil => true
  | .node l t a r => l.tagged tag && decide (t = tag a) && r.tagged tag

/-- **A tag names only a value of that tag.** Whatever a tagged tree finds at `x` has the tag
`x`, for every tree, whatever its shape. -/
theorem find?_tag {α : Type} {tag : α → Int} :
    ∀ {tr : TagTree α}, tr.tagged tag = true → ∀ {x : Int} {a : α}, tr.find? x = some a →
      x = tag a
  | .nil, _, _, _, h => by simp [find?] at h
  | .node l t b r, ht, x, a, h => by
    simp only [tagged, Bool.and_eq_true, decide_eq_true_eq] at ht
    cases h1 : lt x t <;> cases h2 : lt t x <;> simp only [find?, h1, h2] at h
    · have n1 : ¬ x < t := fun hl => by simp [lt_iff.mpr hl] at h1
      have n2 : ¬ t < x := fun hl => by simp [lt_iff.mpr hl] at h2
      cases h; omega
    · exact find?_tag ht.2 h
    · exact find?_tag ht.1.1 h
    · exact find?_tag ht.1.1 h

/-- A tag that no value has names nothing. -/
theorem find?_eq_none {α : Type} {tag : α → Int} {tr : TagTree α} (h : tr.tagged tag = true)
    {x : Int} (hx : ∀ a, x ≠ tag a) : tr.find? x = none := by
  cases hf : tr.find? x with
  | none => rfl
  | some a => exact absurd (find?_tag h hf) (hx a)

end TagTree

end Zig
