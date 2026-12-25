import ZigLean.Sep.Fsym.AutoAll
import ZigLean.Sep.Inv.Swept

/-!
# An existential's witnesses in a state atom's arguments (`docs/proof-automation.md`, ledger #atom-args-normal-form)

The stores of `counted.pairAt`'s body (`acc[0] += 1; acc[1] += 2`) leave the array's list as
`arr_store` states it, `([a, b].set 0 x).set (1#64).toNat y`, and its invariant owns
`∃ w₀ w₁, … ⋆ up (arr p [w₀, w₁])`. The planner matches the pattern's list constructors against
the value's head normal form (`matchArgs`), so `?w₀ := x` and `?w₁ := y`; the match itself is
proved (`proveEq`) and checked by the kernel.

Then items of literal collections, which match by their normal forms, and the atoms next to one that
matched up to an equation, which are dropped or framed as without it.
-/

namespace SepAuto.AtomArgs

open Zig Zig.FAssn Zig.Auto

/-- Two stores into a two-item array, into an invariant's existential list. -/
theorem store_pair (p : Ptr) (a b x y : BitVec 64) :
    FTotalTriple (up (arr p [a, b]))
      (Zig.store (α := BitVec 64) 8 p x >>= fun _ => Zig.store (α := BitVec 64) 8 (p.elem 8 1) y)
      (fun _ => FAssn.ex fun w₀ : BitVec 64 => FAssn.ex fun w₁ : BitVec 64 =>
        ⟪w₀ = x ∧ w₁ = y⟫ ⋆ up (arr p [w₀, w₁])) := by
  fsym

/-- The witnesses by value: a cell's fact through the witness. -/
theorem store_pair_toNat (p : Ptr) (a b x y : BitVec 64) (hx : x.toNat = a.toNat + 1) :
    FTotalTriple (up (arr p [a, b]))
      (Zig.store (α := BitVec 64) 8 p x >>= fun _ => Zig.store (α := BitVec 64) 8 (p.elem 8 1) y)
      (fun _ => FAssn.ex fun w₀ : BitVec 64 => FAssn.ex fun w₁ : BitVec 64 =>
        ⟪w₀.toNat = a.toNat + 1⟫ ⋆ up (arr p [w₀, w₁])) := by
  fsym

set_option linter.unusedVariables false in
/-- The items swapped: the witnesses are the stored values, whose facts then fail. -/
example (p : Ptr) (a b x y : BitVec 64) (hxy : x ≠ y) : True := by
  fail_if_success
    have : FTotalTriple (up (arr p [a, b]))
        (Zig.store (α := BitVec 64) 8 p x >>= fun _ => Zig.store (α := BitVec 64) 8 (p.elem 8 1) y)
        (fun _ => FAssn.ex fun w₀ : BitVec 64 => FAssn.ex fun w₁ : BitVec 64 =>
          ⟪w₀ = y ∧ w₁ = x⟫ ⋆ up (arr p [w₀, w₁])) := by
      fsym
  trivial

set_option linter.unusedVariables false in
/-- A list of another length: no match. -/
example (p : Ptr) (a b x y : BitVec 64) : True := by
  fail_if_success
    have : FTotalTriple (up (arr p [a, b]))
        (Zig.store (α := BitVec 64) 8 p x >>= fun _ => Zig.store (α := BitVec 64) 8 (p.elem 8 1) y)
        (fun _ => FAssn.ex fun w₀ : BitVec 64 => FAssn.ex fun w₁ : BitVec 64 =>
          FAssn.ex fun w₂ : BitVec 64 => up (arr p [w₀, w₁, w₂])) := by
      fsym
  trivial

/-! ## Items of literal collections (ledger #literal-vector-item-atoms)

The program's normal form reads an item of `#v[a, b]` as the list's (`[a, b][i]`); a state and a
postcondition say it as they were stated. The two have one head at two types, and match by their
normal forms (`headNorm?`), whatever the item's type, the length and the index. -/

section Items

/-- Two fields. -/
structure Two where
  x : BitVec 32
  p : Option Ptr

theorem item_ptr (a b : Ptr) (i : Nat) (h : i < 2) (v : BitVec 32) :
    FTotalTriple (up (pts ([a, b][i]) 4 v) ⋆ plain) (pure ()) (fun _ => up (pts (#v[a, b][i]) 4 v) ⋆ plain) := by
  fsym

-- Any resource about a value (included: the rejected statements below name it in their proofs only).
variable (Of : {α : Type} → α → FAssn)
include Of

/-- The other way round, and an array's item. -/
theorem item_ptr' (a b c : Ptr) (i : Nat) (h : i < 3) (v : BitVec 32) :
    FTotalTriple (up (pts (#v[a, b, c][i]) 4 v) ⋆ Of (#[a, b, c][i])) (pure ())
      (fun _ => up (pts (#[a, b, c][i]) 4 v) ⋆ Of ([a, b, c][i])) := by
  fsym

/-- An optional, a word, a list and a struct, in any atom. -/
theorem item_types (a b : Option Ptr) (v w : BitVec 32) (xs ys : List Nat) (s t : Two) (i : Nat) (h : i < 2) :
    FTotalTriple (Of ([a, b][i]) ⋆ Of ([v, w][i]) ⋆ Of ([xs, ys][i]) ⋆ Of ([s, t][i])) (pure ())
      (fun _ => Of (#v[s, t][i]) ⋆ Of (#v[xs, ys][i]) ⋆ Of (#v[v, w][i]) ⋆ Of (#v[a, b][i])) := by
  fsym

/-- Under a constructor and a projection. -/
theorem item_inside (a b : Option Ptr) (s t : Two) (i : Nat) (h : i < 2) :
    FTotalTriple (Of (some [a, b][i]) ⋆ Of ([s, t][i].p)) (pure ())
      (fun _ => Of (some #v[a, b][i]) ⋆ Of (#v[s, t][i].p)) := by
  fsym

/-- The index as a word's value, and another word of the same value. -/
theorem item_index (a b : Option Ptr) (i j : BitVec 64) (h : i.toNat < 2) (e : j.toNat = i.toNat) :
    FTotalTriple (Of ([a, b][i.toNat])) (pure ()) (fun _ => Of (#v[a, b][j.toNat])) := by
  fsym

/-- At a literal index the item is the value itself. -/
theorem item_literal (a b : Option Ptr) (v w : BitVec 32) (s t : Two) :
    FTotalTriple (Of a ⋆ Of w ⋆ Of t) (pure ()) (fun _ => Of (#v[a, b][0]) ⋆ Of (#v[v, w][1]) ⋆ Of (#v[s, t][1])) := by
  fsym

/-- The bound found by a fact of the postcondition, and an item that is still unknown. -/
theorem item_bound (a b : Option Ptr) (v w : BitVec 32) (i : BitVec 64) (h : i.toNat < 2) :
    FTotalTriple (Of ([a, b][i.toNat]) ⋆ Of ([v, w][i.toNat])) (pure ()) (fun _ => FAssn.ex fun x : Option Ptr =>
      FAssn.ex fun y : BitVec 32 => inBounds 2 i.toNat fun h => Of (#v[x, b][i.toNat]'h) ⋆ Of (#v[v, y][i.toNat]'h)) := by
  fsym

section
set_option linter.unusedVariables false

/-- Rejected: another item, another collection, the items swapped. -/
example (a b c : Option Ptr) (i j : Nat) (h : i < 2) (h' : j < 2) (hc : a ≠ c) : True := by
  fail_if_success
    have : FTotalTriple (Of ([a, b][i])) (pure ()) (fun _ => Of (#v[a, b][j])) := by fsym
  fail_if_success
    have : FTotalTriple (Of ([a, b][i])) (pure ()) (fun _ => Of (#v[c, b][i])) := by fsym
  fail_if_success
    have : FTotalTriple (Of ([a, b][i])) (pure ()) (fun _ => Of (#v[b, a][i])) := by fsym
  trivial

/-- Rejected: an item past the bound. -/
example (a b : Option Ptr) (i : BitVec 64) (h : i.toNat < 3) : True := by
  fail_if_success
    have : FTotalTriple emp (pure ()) (fun _ => inBounds 2 i.toNat fun _ => emp) := by fsym
  trivial

/-- Rejected: another item of a literal index, a word's too. -/
example (a b : Option Ptr) (v w : BitVec 32) : True := by
  fail_if_success
    have : FTotalTriple (Of b) (pure ()) (fun _ => Of (#v[a, b][0])) := by fsym
  fail_if_success
    have : FTotalTriple (Of v) (pure ()) (fun _ => Of (#v[v, w][1])) := by fsym
  trivial

end

end Items

/-! ## Items at a literal index (ledger #item-read-ranks-after-free-atom)

`#v[a, b][0]'h` is `a` by `rfl`, whatever proves the bound. Both the postcondition's atoms and the state's
name the item itself before the planner ranks them (`literalItem?`), so an atom that fits every item
(`C ?ns ?x`) is matched after the one that names the item. -/

section LiteralItems

variable (C : List Nat → Option Ptr → FAssn) (P : Ptr → Option Ptr → FAssn)
  (a b : Ptr) (x y : Option Ptr) (n m : List Nat)

/-- The first of two list heads, with its list; the bound is a fact's. -/
def headAt (v : Vector Ptr 2) (i : Nat) : FAssn :=
  inBounds 2 i fun h => FAssn.ex fun x : Option Ptr => FAssn.ex fun ns : List Nat => P v[i] x ⋆ C ns x

/-- The other item's atoms come first in the state. -/
theorem head_other_first :
    FTotalTriple (C m y ⋆ P b y ⋆ C n x ⋆ P a x) (pure ()) (fun _ => headAt C P #v[a, b] 0 ⋆ C m y ⋆ P b y) := by
  unfold headAt; fsym

theorem head_own_first :
    FTotalTriple (P a x ⋆ C n x ⋆ P b y ⋆ C m y) (pure ()) (fun _ => headAt C P #v[a, b] 0 ⋆ C m y ⋆ P b y) := by
  unfold headAt; fsym

/-- At a loop's entry: the precondition of a contract, both items, the second at the index `0 + 1`. -/
theorem heads_at_entry (c : Vector Ptr 2 → MemM Unit)
    (h : ∀ v, FTotalTriple (headAt C P v 0 ⋆ headAt C P v (0 + 1)) (c v) (fun _ => emp)) :
    FTotalTriple (C m y ⋆ P b y ⋆ C n x ⋆ P a x) (c #v[a, b]) (fun _ => emp) := by
  unfold headAt at h; fsym [h]

/-- The state names the item as an item. -/
theorem head_in_state :
    FTotalTriple (C m y ⋆ P b y ⋆ C n x ⋆ P #v[a, b][0] x) (pure ())
      (fun _ => (FAssn.ex fun x : Option Ptr => FAssn.ex fun ns : List Nat => P a x ⋆ C ns x) ⋆ C m y ⋆ P b y) := by
  fsym

/-- Inside a larger term: a field's address and a projection. -/
theorem head_inside (e : Ptr × Nat) :
    FTotalTriple (C m y ⋆ P (b.add 8) y ⋆ C n x ⋆ P ((a.add 16).add 8) x ⋆ C n y ⋆ P e.1 y) (pure ())
      (fun _ => inBounds 2 0 fun h => (FAssn.ex fun x : Option Ptr => FAssn.ex fun ns : List Nat =>
          P ((#v[a, b][0].add 16).add 8) x ⋆ C ns x) ⋆
        (FAssn.ex fun ns : List Nat => P (#v[e, e][0]).1 y ⋆ C ns y) ⋆ C m y ⋆ P (b.add 8) y) := by
  fsym

/-- The state names an item only in a proof. -/
theorem item_in_proof (Z : (k : Nat) → 0 < k → FAssn) :
    FTotalTriple (Z 2 (id (α := 0 < #v[2, 3][0]) (by decide))) (pure ()) (fun _ => Z 2 (by decide)) := by
  fsym

-- The rejected statements are hypotheses' premises: each elaborates, and `fsym` does not prove it.

/-- The harness of the rejected statements, on one that holds. -/
example (yes : a ≠ b → FTotalTriple (C n x ⋆ P b x) (pure ()) (fun _ => headAt C P #v[a, b] 1) → False)
    (hab : a ≠ b) : False := by
  refine (yes hab ?_).elim; unfold headAt; fsym; done

/-- Rejected: the item is another address, in the postcondition and in the state. -/
example (no : a ≠ b → FTotalTriple (C n x ⋆ P a x) (pure ()) (fun _ => headAt C P #v[a, b] 1) → False)
    (no' : a ≠ b → FTotalTriple (P #v[a, b][1] x) (pure ()) (fun _ => P a x) → False) (hab : a ≠ b) : True := by
  fail_if_success (refine (no hab ?_).elim; unfold headAt; fsym; done)
  fail_if_success (refine (no' hab ?_).elim; fsym; done)
  trivial

/-- Rejected: an index past the literal, and an item of a vector that is no literal. -/
example (v : Vector Ptr 2)
    (no : FTotalTriple (C n x ⋆ P b x) (pure ()) (fun _ => headAt C P #v[a, b] 2) → False)
    (no' : FTotalTriple (C n x ⋆ P a x) (pure ()) (fun _ => headAt C P v 0) → False) : True := by
  fail_if_success (refine (no ?_).elim; unfold headAt; fsym; done)
  fail_if_success (refine (no' ?_).elim; unfold headAt; fsym; done)
  trivial

-- The normal form itself: the item, or nothing for a computed index, an index past the end, another collection.
open Lean Meta Elab in
run_cmd Command.liftTermElabM do
  let v2 := mkApp2 (mkConst ``Vector [0]) (mkConst ``Nat) (mkNatLit 2)
  withLocalDeclD `v v2 fun v => withLocalDeclD `i (mkConst ``Nat) fun i => do
    let lt (x y : Expr) := mkAppM ``LT.lt #[x, y]
    withLocalDeclD `h (← lt i (mkNatLit 2)) fun h => do
    withLocalDeclD `w (← lt (mkNatLit 2) (mkNatLit 2)) fun w => do
      let lit ← Term.elabTermAndSynthesize (← `((#v[7, 9] : Vector Nat 2))) (some v2)
      let valid ← withLocalDeclD `xs v2 fun xs => withLocalDeclD `i (mkConst ``Nat) fun i => do
        mkLambdaFVars #[xs, i] (← lt i (mkNatLit 2))
      let read (c i h : Expr) := mkAppOptM ``GetElem.getElem #[none, none, none, valid, none, c, i, h]
      let bound ← mkFreshExprMVar (← lt (mkNatLit 1) (mkNatLit 2))
      let some it := literalItem? (← read lit (mkNatLit 1) bound) | throwError "the item is not read"
      unless ← isDefEq it (mkNatLit 9) do throwError "another item: {it}"
      for (c, i, h) in [(lit, i, h), (lit, mkNatLit 2, w), (v, mkNatLit 1, bound)] do
        if let some it := literalItem? (← read c i h) then throwError "{c}[{i}] is read as {it}"

end LiteralItems

/-! ## The atoms next to one that matched up to an equation (ledger #drop-after-equation-match)

`At p w`'s bound occurs in a proof only, and a fact finds it after the atoms are matched: the state's
atom, restated as the pattern's instance, names the unknown bound meanwhile. An atom that the
postcondition does not name is dropped (`@[fsym_drop]`) or framed next to it all the same. -/

section Drop

/-- A value behind a field. -/
structure Box where
  val : BitVec 32

/-- `p`, by a bound. -/
def same {n : Nat} (_ : 0 < n) (p : Ptr) : Ptr := p

/-- A cell whose address names a bound. -/
def At (p : Ptr) (w : BitVec 32) : FAssn :=
  FAssn.ex fun h : Below 0 2 => ⟪Found h⟫ ⋆ up (pts (same h.lt p) 4 w)

theorem drop_after_eq (p : Ptr) (b : Box) (v : BitVec 32) (e : b.val = v) :
    FTotalTriple (spent 1 ⋆ up (pts (same (n := 2) (by decide) p) 4 b.val)) (pure ()) (fun _ => At p v) := by
  unfold At; fsym

/-- Two atoms by an equation each, two dropped. -/
theorem drop_after_eqs (p q : Ptr) (b c : Box) (v w : BitVec 32) (e : b.val = v) (e' : c.val = w) :
    FTotalTriple (spent 1 ⋆ up (pts (same (n := 2) (by decide) p) 4 b.val) ⋆ known 3 7 ⋆
      up (pts (same (n := 2) (by decide) q) 4 c.val)) (pure ()) (fun _ => At p v ⋆ At q w) := by
  unfold At; fsym

theorem frame_after_eq (R : FAssn) (p : Ptr) (b : Box) (v : BitVec 32) (e : b.val = v) :
    FTotalTriple (up (pts (same (n := 2) (by decide) p) 4 b.val) ⋆ R) (pure ()) (fun _ => At p v ⋆ R) := by
  unfold At; fsym

/-- Rejected: an atom without a drop lemma stays (a cell is not lost). -/
example (p q : Ptr) (b : Box) (v : BitVec 32) (e : b.val = v) : True := by
  fail_if_success
    have : FTotalTriple (up (pts q 4 v) ⋆ up (pts (same (n := 2) (by decide) p) 4 b.val)) (pure ())
        (fun _ => At p v) := by unfold At; fsym
  trivial

end Drop

end SepAuto.AtomArgs
